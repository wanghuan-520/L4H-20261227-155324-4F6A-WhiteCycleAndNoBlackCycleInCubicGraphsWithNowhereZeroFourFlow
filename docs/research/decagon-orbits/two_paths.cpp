// SPDX-License-Identifier: CC-BY-4.0
// Terminal i has color 1,2 or 3. Encode ten such choices as a ternary index.
// Test only singleton switches and unions of two paths from the SAME pairing.
#include <array>
#include <cstdint>
#include <iostream>
#include <cassert>
#include <vector>

namespace {
constexpr int n = 10;
constexpr int size = 59049;
using Colors = std::array<int,n>;
using Set = std::array<bool,size>;
constexpr int base(int i) { return i==0 ? 1 : 3*base(i-1); }
static_assert(base(n)==size);

Colors decode(int code) {
    Colors s{};
    for (auto& c:s) {
        c=1+code%3;
        code/=3;
    }
    return s;
}

// An offset acts on *every* index in the current list of prior offsets.
// Since endpoints are disjoint, ternary digit corrections add exactly.
bool possible(const Colors& s,int code,int d,const Set& old,
              unsigned free,std::vector<int>& offsets,bool pairs) {
    if (!free) return true;
    int i=__builtin_ctz(free);
    free ^= 1U<<i;
    for (unsigned b=free;b;b&=b-1) {
        int j=__builtin_ctz(b);
        int z=((s[i]^d)-s[i])*base(i)+((s[j]^d)-s[j])*base(j);
        bool good=old.at(code+z);
        if (pairs) {
            for (int t:offsets) {
                if (!old.at(code+z+t)) { good=false; break; }
            }
        }
        if (good) {
            offsets.push_back(z);
            if (possible(s,code,d,old,free^(1U<<j),offsets,pairs)) return true;
            offsets.pop_back();
        }
    }
    return false;
}

bool viable(int code,const Set& old,bool pairs) {
    auto s=decode(code);
    for (int d=1;d<=3;++d) {
        unsigned mask=0;
        for(int i=0;i<n;++i) if(s[i]!=d) mask |= 1U<<i;
        assert(__builtin_popcount(mask)%2==0);
        std::vector<int> offsets;
        if (!possible(s,code,d,old,mask,offsets,pairs)) return false;
    }
    return true;
}

void run(bool pairs) {
    Set safe{}, extends{};
    int total=0;
    for (int code=0;code<size;++code) {
        std::array<int,4> hist{};
        int h=0;
        for(int c:decode(code)) {
            h ^= c;
            ++hist[h];
        }
        if(h!=0) continue;
        ++total;
        safe[code]=true;
        for (int f:hist) {
            if(f==1) safe[code]=false;
            if(f==0) extends[code]=true;
        }
    }
    assert(total==14763);
    for(int round=0;;++round) {
        int alive=0, full=0;
        Set next{};
        for(int w=0;w<size;++w) if(safe[w]) {
            if(extends[w]) ++alive; else ++full;
            next[w]=viable(w,safe,pairs);
        }
        std::cout<<(pairs?"two":"one")<<" "<<round<<" "<<alive<<" "<<full<<"\n";
        if(!alive || safe==next) {
            assert(pairs ? (round==4 && alive==0 && full==5340) :
                          (round==4 && alive==963 && full==5880));
            return;
        }
        safe=next;
    }
}
}
int main() { run(false); run(true); }
