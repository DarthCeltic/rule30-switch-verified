#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>

// Independent scalar replay of GENERALIZATION.json's radius-10 S2 protocol.
// Initial row positions -10..10; c(0,0)=0. Mask bit j is distance j+1
// from the center (west mask negative, east mask positive).
static inline int rule30(int l, int c, int r) { return l ^ (c | r); }

static std::string west_state(const std::array<int,21>& a) {
  std::string s;
  for (int j=1;j<=7;++j) s.push_back(char('0'+a[10-j]));
  return s;
}

static void advance(const std::array<int,21>& a, std::array<int,21>& b, int t) {
  b=a;
  int lo=-10+t+1, hi=10-t-1;
  for (int p=lo;p<=hi;++p)
    b[10+p]=rule30(a[10+p-1],a[10+p],a[10+p+1]);
}

int main() {
  const std::string wanted="00100100100";
  std::map<std::pair<std::string,std::string>, uint64_t> edge_count;
  std::map<std::pair<std::string,std::string>, std::set<std::string>> wtraces;
  std::map<std::string, std::set<std::string>> from_wtraces;
  std::map<std::pair<std::string,std::string>, uint32_t> example;
  uint64_t valid=0;
  for (uint32_t wm=0; wm<(1u<<10); ++wm) {
    for (uint32_t em=0; em<(1u<<10); ++em) {
      std::array<int,21> a{};
      a[10]=0;
      for (int j=0;j<10;++j) {
        a[10-(j+1)]=(wm>>j)&1u;
        a[10+(j+1)]=(em>>j)&1u;
      }
      std::string from=west_state(a), ctr;
      bool ok=true;
      for (int t=0;t<=10;++t) {
        ctr.push_back(char('0'+a[10]));
        if (ctr.back()!=wanted[t]) {ok=false;break;}
        if (t<10) { std::array<int,21> b; advance(a,b,t); a=b; }
      }
      if (!ok) continue;
      ++valid;
      std::array<int,21> q{};
      q[10]=0;
      for (int j=0;j<10;++j) {
        q[10-(j+1)]=(wm>>j)&1u;
        q[10+(j+1)]=(em>>j)&1u;
      }
      std::string w4;
      for (int t=0;t<3;++t) {
        w4.push_back(char('0'+q[9]));
        std::array<int,21> nq; advance(q,nq,t); q=nq;
      }
      w4.push_back(char('0'+q[9]));
      std::string to=west_state(q);
      auto e=std::make_pair(from,to);
      ++edge_count[e];
      wtraces[e].insert(w4);
      from_wtraces[from].insert(w4);
      if (!example.count(e)) example[e]=(wm<<10)|em;
    }
  }
  std::cout << "valid_paired_cones " << valid << "\n";
  std::cout << "edges " << edge_count.size() << "\n";
  for (const auto& [e,n] : edge_count) {
    std::cout << e.first << " " << e.second << " count=" << n
              << " example=" << example[e] << " W1traces=";
    for (const auto& s:wtraces[e]) std::cout << s << ",";
    std::cout << "\n";
  }
  std::cout << "BY_FROM\n";
  for (const auto& [s,ts]:from_wtraces) {
    std::cout << s << " ";
    for (const auto& t:ts) std::cout << t << ",";
    std::cout << "\n";
  }
}
