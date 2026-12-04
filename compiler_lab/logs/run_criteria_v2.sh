#!/bin/bash
# Re-run the criteria audit with the tier-2 breakdown columns appended
# (tier2_blessed_simplified / _full / _neither, simpl_bless_full_refuse,
#  published_briggs_derivation_check).  Same graphs, same predicates: the
# pre-existing columns must come back byte-identical to criteria_audit_n1_7.log
# and criteria_audit_n8.log, which is the control on the edit.
cd /home/c2412/projects/lean-lab/compiler_lab/oracles || exit 1
LOG=../logs/criteria_audit_v2_n1_8.log
: > "$LOG"
for n in 1 2 3 4 5 6 7 8; do
  echo "--- n=$n $(date '+%T') ---" >> "$LOG"
  ./criteria_audit "$n" 0 1 3600 >> "$LOG" 2>&1
  echo "exit=$?" >> "$LOG"
done
echo "criteria v2 done: $(date)" >> "$LOG"
