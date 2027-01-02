#!/usr/bin/env bash
# Run from the repository root with the pinned Lean and Mathlib on LEAN_PATH.
set -euo pipefail
python3 MovingFrames/phase01.py
python3 MovingFrames/examples.py
python3 MovingFrames/ray_control.py
python3 MovingFrames/fibre_control.py
python3 MovingFrames/so4_census.py
python3 MovingFrames/very_even_census.py
python3 MovingFrames/rank_invariant.py
python3 MovingFrames/cauchy_binet_control.py
python3 MovingFrames/review_control.py
python3 MovingFrames/laplace_control.py
python3 MovingFrames/lagrangian_control.py
python3 MovingFrames/square_control.py
python3 MovingFrames/lagrangian_census.py
python3 MovingFrames/mixed_control.py
python3 MovingFrames/uniform_control.py
python3 MovingFrames/jordan_control.py
python3 MovingFrames/orbit_control.py
python3 MovingFrames/so4_control.py
python3 MovingFrames/centralizer_control.py
python3 MovingFrames/hecke_control.py
python3 MovingFrames/sp4_control.py
python3 MovingFrames/forms_control.py
python3 MovingFrames/swap_control.py
python3 MovingFrames/types_control.py
python3 MovingFrames/construct_control.py
python3 MovingFrames/congruence_control.py
python3 MovingFrames/partition_control.py
python3 MovingFrames/split_control.py
python3 MovingFrames/alternating_control.py
python3 MovingFrames/sharp_control.py
python3 MovingFrames/tight_control.py
python3 MovingFrames/prime_control.py
python3 MovingFrames/order_control.py
python3 MovingFrames/lcm_control.py
python3 MovingFrames/power_control.py
python3 MovingFrames/step_control.py
python3 MovingFrames/bound_density.py 200000
python3 MovingFrames/density_constant.py 1000000
python3 MovingFrames/factor_control.py
python3 MovingFrames/split_primes.py 200000
python3 MovingFrames/wss_split.py 3000
python3 MovingFrames/lucas_wieferich.py 20000
python3 MovingFrames/index_dist.py 200000 quartic
python3 MovingFrames/quartic_law.py 3 200000 2 3
python3 MovingFrames/quartic_reduce.py 200000
python3 MovingFrames/octic_classes.py 2000000
python3 MovingFrames/quotient_uniform.py 200000 2 3
python3 MovingFrames/quotient_uniform.py 200000 2 1 inert
python3 MovingFrames/unit_order.py 3 100000
python3 MovingFrames/quartic_eight.py 100000
python3 MovingFrames/quartic_odd.py 100000
python3 MovingFrames/unit_predict.py 50000
python3 MovingFrames/unit_random.py 200000
python3 MovingFrames/max_depth.py 200000 2 1
python3 MovingFrames/mean_depth.py 200000 2 1
python3 MovingFrames/joint_depth.py 200000
python3 MovingFrames/eisenstein_cubic.py 200000
python3 MovingFrames/eisenstein_law.py 5 200000
python3 MovingFrames/eisenstein_depth.py 200000 3 1
python3 MovingFrames/sqrt2_depth.py 200000 3 1
python3 MovingFrames/ring_mean.py run 200000 w 3 1
python3 MovingFrames/ring_index.py run 200000 s 1 1
python3 MovingFrames/real_depth.py run 200000 3 1
python3 MovingFrames/real_constant.py 7 -7
python3 MovingFrames/real_constant3.py 13
python3 MovingFrames/real_depth_d.py run 200000 4 1 3 3 2 1
python3 MovingFrames/unit_two_density.py 100000
python3 MovingFrames/unit_sq_class.py 100000
python3 MovingFrames/unit_higher.py 100000 2 13
python3 MovingFrames/unit_index.py 2 50
python3 MovingFrames/cube_witness.py | tail -1
python3 MovingFrames/eisenstein_disc.py 5 20000
gcc -O2 -o /tmp/eis_check MovingFrames/eisenstein_fast.c -lm && /tmp/eis_check 5 20000
/tmp/eis_check 5 100000 --primes
/tmp/eis_check 5 100000 --omega
gcc -O2 -o /tmp/eh3_check MovingFrames/eisenstein_h3.c -lm && /tmp/eh3_check 5 20000
gcc -O2 -o /tmp/eh3b_check MovingFrames/eisenstein_h3b.c -lm && /tmp/eh3b_check 5 300000 > /tmp/eh3b.txt && python3 MovingFrames/eisenstein_beta.py /tmp/eh3b.txt | tail -1
gcc -O2 -o /tmp/rcn_check MovingFrames/real_classno.c -lm && /tmp/rcn_check 5 300000 > /tmp/rcn.txt && python3 MovingFrames/eisenstein_real3.py /tmp/rcn.txt /tmp/eh3b.txt > /tmp/rcn_fit.txt && head -1 /tmp/rcn_fit.txt
gcc -O2 -o /tmp/ecube_check MovingFrames/eisenstein_cube.c -lm && /tmp/ecube_check 5 200000 > /tmp/ecube.txt && head -2 /tmp/ecube.txt
gcc -O2 -o /tmp/ecube2_check MovingFrames/eisenstein_cube2.c -lm && /tmp/ecube2_check 5 300000 > /tmp/ecube2.txt && python3 MovingFrames/eisenstein_cube2.py /tmp/ecube2.txt > /tmp/ecube2_fit.txt && tail -1 /tmp/ecube2_fit.txt
gcc -O2 -o /tmp/eram_check MovingFrames/eisenstein_ram.c -lm && /tmp/eram_check 0 300000 > /tmp/eram.txt && python3 MovingFrames/eisenstein_ram.py --dbins 1 /tmp/eram.txt > /tmp/eram_fit.txt && tail -1 /tmp/eram_fit.txt
python3 MovingFrames/real_constant5.py 11
python3 MovingFrames/real_depth_d.py run 200000 4 1 3 5 9 4
gcc -O2 -o /tmp/lwu_check MovingFrames/lw_units.c && /tmp/lwu_check 2 3 2 0 2000000
python3 MovingFrames/unit_wieferich_many.py /tmp/lwu_check 51 120 100000 MovingFrames/units143.txt | tail -1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/MovingFrames"
export LEAN_PATH="$out:${LEAN_PATH:-}"
for phase in Phase02 Phase03 Phase04 Phase05 Phase06 Phase07 Phase08 Phase09 Phase10 Phase11 Phase12 Phase13 Phase14 Phase15 Phase16 Phase17 Phase18 Phase19 Phase20 Phase21 Phase22 Phase23 Phase24 Phase25 Phase26 Phase28 Phase31 Phase32 Phase33 Phase34 Phase35 Phase36 Phase37 Phase39 Phase40 Phase41 Phase42 Phase43 Phase44 Phase45 Phase46 Phase47 Phase48 Phase49 Phase50 Phase51 Phase52 Phase53 Phase54 Phase55 Phase56 Phase57 Phase58 Phase59 Phase60 Phase61 Phase62 Phase63 Phase64 Phase65 Phase66 Phase67 Phase68 Phase69 Phase70 Phase71 Phase72 Phase74 Phase76 Phase78 Phase79 Phase81 Phase84 Phase85 Phase94 Phase95 Phase106 Phase114 Phase115 Phase116 Phase117 Phase121 Phase122 Phase130 Phase131 Phase132 Phase135 Phase138 Phase145 Phase176 Phase190; do
  lean -DwarningAsError=true -o "$out/MovingFrames/$phase.olean" "MovingFrames/$phase.lean" | tee -a "$out/audit"
done
lean -DwarningAsError=true MovingFrames/Audit.lean | tee -a "$out/audit"
if grep -q 'sorryAx' "$out/audit"; then exit 1; fi
