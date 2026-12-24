"""Bitplane simulation of Rule 30 west-boundary sweep for artifact audit.
Bit m of each Python int corresponds to initial west mask m (bit k-1 = W_k(0)).
"""
def bitplane(b, R):
    # bit m = ((m >> b) & 1), for m in 0..2^R-1
    N = 1 << R
    if b >= R:
        return 0
    z = 1 << b
    pat = ((1 << z) - 1) << z
    span = 2 * z
    while span < N:
        pat |= pat << span
        span <<= 1
    return pat

def all_masks_bits(R):
    return (1 << (1 << R)) - 1

def state_in_set_cond(W, P, states):
    """W list indexed 1..; returns bigint mask over initial masks whose
    7-bit (or P-bit) prefix W1..WP is one of `states` (strings nearest-to-farthest)."""
    # For each allowed state build conjunction over positions
    # complement within finite mask range of length Nbits
    Nbits = 1 << (W[0].bit_length() - 1)  # only works if W0 nonzero; pass allbits instead
    raise RuntimeError('use state_cond(W,P,states,allbits)')

def state_cond(W, P, states, allbits):
    cond = 0
    for s in states:
        c = allbits
        for j,ch in enumerate(s, start=1):
            if ch == '1':
                c &= W[j]
            else:
                c &= (allbits ^ W[j])
        cond |= c
    return cond

def run_sweep(R, P, word, states, mode='projection', cap_blocks=24, verbose=False, state_width=None):
    """Simulate all initial west masks of exact support width R (top bit 1).
    mode='projection': at every aligned block (t multiple P) require prefix W1..WP in states.
    mode='black': at every phase c(t)=1 require W1(t)=1 xor c(t+1).
    Returns dict with first_failure_block, failure_phase (black), survivors_before, witness (max mask), alive_final_count, steps.
    """
    Q = state_width if state_width is not None else P
    N = 1 << R
    allbits = (1 << N) - 1
    valid = bitplane(R-1, R)  # masks with top bit R-1 = 1, i.e. [2^(R-1), 2^R-1]
    Tmax = cap_blocks * P + P
    Lmax = Tmax + P + 2
    W = [0] * (Lmax + 2)
    for i in range(1, Lmax + 1):
        W[i] = bitplane(i-1, R) if i <= R else 0
    c = [int(ch) for ch in word]
    alive = valid
    fail_block = None; fail_phase = None; surv_before = None; witness = None
    block_start_alive = valid
    block_start_block = 0
    survivor_mask = None
    t = 0
    while t <= cap_blocks * P and alive:
        if t % P == 0:
            block_start_alive = alive
            block_start_block = t // P
        # checks
        conds = []
        if mode == 'projection':
            if t % P == 0:
                cond = state_cond(W, Q, states, allbits)
                prev = alive
                alive = alive & cond
                if alive == 0 and fail_block is None:
                    fail_block = t // P
                    surv_before = prev.bit_count()
                    witness = prev.bit_length() - 1  # highest set bit
                    survivor_mask = prev
                    break
        else:  # black
            ct = c[t % P]
            if ct == 1:
                target = 1 ^ c[(t + 1) % P]
                cond = W[1] if target == 1 else (allbits ^ W[1])
                prev = alive
                alive = alive & cond
                if alive == 0 and fail_block is None:
                    fail_block = t // P
                    fail_phase = t % P
                    surv_before = block_start_alive.bit_count()
                    witness = block_start_alive.bit_length() - 1
                    survivor_mask = block_start_alive
                    break
        # evolve
        # new W_i = W_{i+1} XOR (W_i OR W_{i-1}) for i>=1; W_0 = c(t)
        ct = c[t % P]
        # only need up to Lmax - t - 1? shrink max index by 1 each step; but W list full zeros
        # compute descending/in new list
        new = [0] * (Lmax + 2)
        # indices needed: up to Lmax - t? To compute checks at t+1 up to time Tmax we need columns...
        maxi = Lmax - t - 1
        for i in range(1, maxi + 1):
            Wim1 = allbits if (i == 1 and ct) else (0 if i == 1 else W[i-1])
            new[i] = W[i+1] ^ (W[i] | Wim1)
        W = new
        t += 1
    return dict(width=R, first_failure_block=fail_block, failure_phase=fail_phase,
                survivors_before=surv_before, witness=witness, steps=t,
                alive_final=alive.bit_count(), survivor_mask=survivor_mask)
