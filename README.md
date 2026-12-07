# Anchor Hamming-Metric Closure Rigidity up to $3\sqrt{3} - 5$, Planar--Nonplanar JBS & Max-$2$-Plane Non-Line Cliffs, Exact Determination $\lambda^*_q(d, 1) = c_q(d, 0)$ for All Prime Powers $q \ge 13$ (Leaving Only $7$ Open), and Universal $\Theta(q^{-2})$ Breaking

Official verification and manuscript repository for **AIRR.SCIENCE `ARR-2026-60ET47YATR841AN6`** by **Lluis Eriksson** (*Independent Researcher, Östersund, Sweden*).

## Main Results

1. **Theorem 1 (Anchor Hamming-Metric Closure Rigidity up to $3\sqrt{3} - 5 \approx 0.19615$ Across All $q \ge 3$):**
   Choosing a primitive root $g$ of $\mathbb{F}_q^\times$ and $s_0 := 1 - g$, the Hamming defect $\delta(z) = 1 - p_{s_0}(z) = \frac{d_H(g A, A - s_0 z)}{2|A|}$ averages $\le \eta_0$ on $A \cap C^*$, guaranteeing an anchor $z_0 \in A \cap C^*$ with $\delta(z_0) \le \eta_0$. Shifting $z_0 = 0$, three-term Hamming triangle inequalities close $C^*$ under $+$ up to $\eta_0 < 3\sqrt{3} - 5$ and under $g$ up to $\eta_0 < \frac{\sqrt{2} - 1}{2} \approx 0.20711$, lifting global finite-$n$ stability to $\eta_0 = \frac{193}{1000}$ ($q \ge 4$) and $\eta_0 = \frac{196}{1000}$ ($q \ge 5$).
2. **Theorem 2 (Planar--Nonplanar Jamison--Brouwer--Schrijver & Max-$2$-Plane $M_L$ Non-Line Cliff):**
   Boosts the all-$d \ge 2$ non-line drop $d_{\min}(q)$ by **$1.20\times$–$5.50\times$** across all 13 previously open prime powers, smashing the Baer subplane barrier on $q \in \{9, 16, 25, 49\}$ ($3.50\times$–$5.49\times$).
3. **Theorem 3 (Concave Quadratic Moment Duality & Exact Determination for ALL Prime Powers $q \ge 13$):**
   Settles **6 more prime powers** (`13, 16, 19, 23, 25, 49`), establishing exact determination $\lambda^*_q(d, 1) = c_q(d, 0) = \prod_{i=1}^d (1 - q^{-i})$ for **all prime powers $q \ge 13$ and all $d \ge 2$** ($> 24{,}615\times$ below $320{,}000$, zero gaps, all Baer squares $q \ge 16$, all powers of $2$ with $q \ge 16$), leaving **only $7$ prime powers open in all of mathematics**: $\{3, 4, 5, 7, 8, 9, 11\}$.
4. **Theorem 4 (Complete Universal $O(1)$-Constant $\Theta(q^{-2})$ Breaking):**
   - **ALL $q \ge 3$ (zero exceptions!), $d \ge 3$:** $\sup_{d \ge 3} \lambda^*_q(d, 1) \le 1 - \frac{1}{q} - \frac{1}{19 q^2}$ (first $B_{\mathrm{cut}}$ breaking of $q = 4$ at $d \ge 3$).
   - **ALL $q \ge 5$:** $\le 1 - \frac{1}{q} - \frac{1}{9 q^2}$ ($d \ge 2$, via concave quadratic duality) and $\frac{1}{7 q^2}$ ($d \ge 3$).
   - **ALL $q \ge 7$:** $\le 1 - \frac{1}{q} - \frac{1}{5 q^2}$ ($d \ge 2$) and $\frac{1}{4 q^2}$ ($d \ge 3$).
   - **ALL $q \ge 8$, $d \ge 2$:** $\le 1 - \frac{1}{q} - \frac{1}{3 q^2}$.
   - **ALL $q \ge 9$, $d \ge 2$:** $\le 1 - \frac{1}{q} - \frac{1}{2 q^2}$.

## Independent Verification

### 1. Zero-Float Pure-Stdlib Python (Dual Independent Verifiers)
```bash
python3 verify_zero_float.py
python3 verify_independent.py
```
Both scripts audit their own ASTs to forbid any float literals, `float()` calls, or non-stdlib imports.

### 2. Zero-Dependency Constructive Lean 4.31.0 (`0 sorry`, `0 warnings`, `0 Classical.choice`)
```bash
cd Lean4
lake build
lake env lean AuditAxioms.lean
```
All 20 audited theorems compile with `0 Mathlib`, `0 sorry`, `0 warnings`, and `0 Classical.choice` (`7` zero-axiom, `1` `[propext]`, `12` `[propext, Quot.sound]`).

## License
MIT License — see [LICENSE](LICENSE).
