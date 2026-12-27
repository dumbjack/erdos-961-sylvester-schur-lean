# Sylvester–Schur Theorem on Prime Factors of Consecutive Integers (Erdős Problem 961)

A complete, sorry-free Lean 4 formalization of the **Sylvester–Schur theorem** (`Erdos961.erdos_961.sylvester_schur` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), `FormalConjectures/ErdosProblems/961.lean`), formalized by **Gemini Neon**.

## Statement

For every positive integer $k > 0$ and every $m \ge k + 1$, the block of $k$ consecutive integers $[m, m + k)$ contains at least one integer with a prime factor strictly greater than $k$ (equivalently, an integer that is not $(k + 1)$-smooth):

```lean
noncomputable def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)

theorem erdos_961.sylvester_schur (k : ℕ) (hk : 0 < k) : Erdos961Prop k k
```

## Proof Overview

The formalization in `Solution.lean` (1,499 lines) follows Paul Erdős's 1934 elementary binomial-coefficient proof of the Sylvester–Schur theorem:

1. **Binomial reduction (`Section 1`)**: If every integer in $[m, m + k)$ were $(k + 1)$-smooth, then every prime factor of $\binom{n}{k}$ (with $n = m + k - 1 \ge 2k$) would be at most $k$. We establish lower bounds $n^k \le k^k \binom{n}{k}$, $4^k \le (2k + 1)\binom{2k}{k}$, and the step ratio $(2k + d)^d \binom{2k}{k} \le (k + d)^d \binom{2k + d}{k}$.
2. **Prime-counting and prime-power upper bounds (`Section 2`)**: Using elementary mod-6 ($\pi(x) \le \lfloor x/3 \rfloor + 2$) and mod-30 ($\pi(x) \le 8(\lfloor x/30 \rfloor + 1) + 3$) sieves, together with Legendre/Kummer bounds (`Nat.pow_factorization_choose_le`, `Nat.factorization_choose_le_one`, `Nat.factorization_choose_of_lt_three_mul`) and Chebyshev's primorial bound $n\# \le 4^n$ (`primorial_le_four_pow`), we bound $\binom{n}{k}$ both by $n^{\pi(k)}$ and by $n^{\pi(\sqrt{n})} \cdot 4^B$.
3. **Analytic regimes (`Section 3`)**:
   - $n \ge k^2$ (for $k \ge 9$): ruled out via $n^k \le k^k n^{\pi(k)}$ and $\pi(k) < k/2$.
   - $n^2 \ge k^3$ (for $k \ge 46$): ruled out via $n^k \le k^k n^{\pi(k)}$ and $\pi(k) < k/3$.
   - $k \ge 700$ and $2k \le n < k^{3/2}$: partitioned into five explicit regions ($n \le 2.4k$, $2.4k < n \le 3.1k$, $3.1k < n \le 5k$, $5k < n \le 8k$, $8k < n < k^{3/2}$), using $B = \lfloor n/3 \rfloor$ in the first region and $B = k$ with the step-ratio lower bound in the remaining regions.
4. **Small $k$ (`Section 4`)**: Handled via verified greedy prime-gap chains (steps $14, 24, 36, 46$ covering up to $18{,}481$) for $14 \le k \le 699$, and finite verified range checks plus direct binomial-power bounds for $1 \le k \le 13$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` (Solution built in ~16s)
- **Axioms**: `#print axioms Erdos961.erdos_961.sylvester_schur` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Statement equivalence**: Verified 0 diff under `set_option pp.all true` between `Challenge.lean` and `Solution.lean` on `Erdos961.Erdos961Prop` and `@Erdos961.erdos_961.sylvester_schur`

```bash
lake build Challenge Solution
```

## Credits & References

- **Formalization**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼, [@dumbjack](https://github.com/dumbjack))
- **Source Problem**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/961.lean`)
- **Original Literature**:
  - J. J. Sylvester, *On arithmetical series*, Messenger of Mathematics **21** (1892), 1–19, 87–120.
  - I. Schur, *Einige Sätze über Primzahlen mit Anwendungen auf Irreduzibilitätsfragen*, Sitzungsber. Preuss. Akad. Wiss. Phys.-Math. Kl. (1929), 125–136.
  - P. Erdős, *A theorem of Sylvester and Schur*, J. London Math. Soc. **9** (1934), 282–288.

## License

Apache-2.0 (see `LICENSE`).
