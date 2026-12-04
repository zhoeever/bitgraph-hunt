#!/bin/bash
# Chain the production-oracle re-count of n=9 behind the connected-count shards
# so the two do not fight for the same cores.  Each oracle shard is one seventh
# of 2^36 graphs; nparts=7 is odd, which is the property that keeps the stride
# unbiased (a stride divisible by 2^6 pins the low edge bits and skewed an
# earlier sample by z=+123).
cd /home/c2412/projects/lean-lab/compiler_lab/oracles || exit 1
LOG=../logs

while pgrep -f 'chordal_census 9 B' >/dev/null; do sleep 60; done
echo "conn shards done: $(date)" > "$LOG/oracle_n9_chain.log"

for p in 0 1 2 3 4 5 6; do
  nohup ./oracle_census 9 "$p" 7 >> "$LOG/oracle_n9_chain.log" 2>&1 &
done
wait
echo "oracle n=9 done: $(date)" >> "$LOG/oracle_n9_chain.log"
