/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter Real

namespace Erdos961

noncomputable def Erdos961Prop (k n : ℕ) : Prop :=
  ∀ m ≥ k + 1, ∃ i ∈ Set.Ico m (m + n), ¬ i ∈ Nat.smoothNumbers (k + 1)

section Proof

/-! ### Section 1: Basic reductions and binomial lower bounds -/

private lemma exists_not_smooth_of_prime_in_Ico {k m p : ℕ} (hm : m ≥ k + 1)
    (hp : p.Prime) (hpm : m ≤ p) (hpk : p < m + k) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  refine ⟨p, ⟨hpm, hpk⟩, ?_⟩
  rw [Nat.mem_smoothNumbers]
  push Not
  intro hp0
  exact ⟨p, (Nat.mem_primeFactorsList hp0).2 ⟨hp, dvd_refl p⟩, by omega⟩

private lemma exists_not_smooth_of_prime_dvd_choose {k m p : ℕ} (hk : 0 < k) (hm : m ≥ k + 1)
    (hp : p.Prime) (hpk : k < p) (hdvd : p ∣ (m + k - 1).choose k) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  have hprod_eq : (m + k - 1).choose k * k.factorial = ∏ i ∈ Finset.Ico m (m + k), i := by
    have h1 : (m + k - 1).descFactorial k = (m + k - 1).choose k * k.factorial :=
      (Nat.descFactorial_eq_factorial_mul_choose (m + k - 1) k).trans (mul_comm _ _)
    rw [← h1]
    have hdesc : ∀ t : ℕ, (m + t - 1).descFactorial t = ∏ i ∈ Finset.Ico m (m + t), i := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have h1 : m + (t + 1) - 1 = (m + t - 1) + 1 := by omega
        rw [h1, Nat.succ_descFactorial_succ, ih]
        have h2 : m + t - 1 + 1 = m + t := by omega
        rw [h2, ← add_assoc, Finset.prod_Ico_succ_top (by omega : m ≤ m + t), mul_comm]
    exact hdesc k
  have hp_dvd_prod : p ∣ ∏ i ∈ Finset.Ico m (m + k), i := by
    rw [← hprod_eq]
    exact dvd_mul_of_dvd_left hdvd _
  have hex : ∀ s : Finset ℕ, p ∣ ∏ i ∈ s, i → ∃ i ∈ s, p ∣ i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro h
      have : p ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using h)
      have := hp.two_le; omega
    | @insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha] at h
      rcases hp.dvd_mul.1 h with hpa | hps
      · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
      · obtain ⟨i, hi, hpi⟩ := ih hps
        exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩
  obtain ⟨i, hi, hpi⟩ := hex _ hp_dvd_prod
  have hi_mem : i ∈ Set.Ico m (m + k) := Finset.mem_Ico.1 hi
  refine ⟨i, hi_mem, ?_⟩
  rw [Nat.mem_smoothNumbers]
  push Not
  intro hi0
  exact ⟨p, (Nat.mem_primeFactorsList hi0).2 ⟨hp, hpi⟩, by omega⟩

private lemma pow_le_pow_mul_choose (n k : ℕ) (hkn : k ≤ n) :
    n ^ k ≤ k ^ k * n.choose k := by
  have h1 : k.factorial * n ^ k ≤ k ^ k * n.descFactorial k := by
    have haux : ∀ j ≤ k, k.descFactorial j * n ^ j ≤ k ^ j * n.descFactorial j := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep : (k - j) * n ≤ k * (n - j) := by
          have hA : (k - j) * n + j * n = k * n := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          have hB : k * (n - j) + k * j = k * n := by
            rw [← mul_add, Nat.sub_add_cancel (by omega)]
          nlinarith
        have hih := ih (by omega)
        calc k.descFactorial (j + 1) * n ^ (j + 1)
            = ((k - j) * n) * (k.descFactorial j * n ^ j) := by
                rw [Nat.descFactorial_succ, pow_succ]; ring
          _ ≤ (k * (n - j)) * (k ^ j * n.descFactorial j) := Nat.mul_le_mul hstep hih
          _ = k ^ (j + 1) * n.descFactorial (j + 1) := by
                rw [Nat.descFactorial_succ, pow_succ]; ring
    have hkk := haux k (le_refl k)
    rwa [Nat.descFactorial_self] at hkk
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : k.factorial * n ^ k ≤ k.factorial * (k ^ k * n.choose k) := by
    calc k.factorial * n ^ k ≤ k ^ k * (k.factorial * n.choose k) := h1
      _ = k.factorial * (k ^ k * n.choose k) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos k)

private lemma four_pow_le_mul_centralBinom (k : ℕ) :
    4 ^ k ≤ (2 * k + 1) * (2 * k).choose k := by
  have hsum : ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j = 4 ^ k := by
    rw [Nat.sum_range_choose, show 4 = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  rw [← hsum]
  calc ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j
      ≤ ∑ _j ∈ Finset.range (2 * k + 1), (2 * k).choose k := by
          apply Finset.sum_le_sum
          intro j _
          simpa [Nat.mul_div_right k (by norm_num : 0 < 2)] using Nat.choose_le_middle j (2 * k)
    _ = (2 * k + 1) * (2 * k).choose k := by simp

private lemma choose_step_ratio (k d : ℕ) :
    (2 * k + d) ^ d * (2 * k).choose k ≤ (k + d) ^ d * (2 * k + d).choose k := by
  have haux : ∀ j ≤ d, (2 * k + d) ^ j * (2 * k).choose k ≤ (k + d) ^ j * (2 * k + j).choose k := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hih := ih (by omega)
      have hrec : (k + j + 1) * (2 * k + j + 1).choose k = (2 * k + j + 1) * (2 * k + j).choose k := by
        have h3 := Nat.add_one_mul_choose_eq (2 * k + j) (k + j)
        rw [← Nat.choose_symm_of_eq_add (show 2 * k + j = k + (k + j) by omega),
            ← Nat.choose_symm_of_eq_add (show 2 * k + j + 1 = k + (k + j + 1) by omega)] at h3
        simpa [add_assoc, mul_comm] using h3.symm
      have hstep : (2 * k + d) * (k + j + 1) ≤ (k + d) * (2 * k + j + 1) := by
        nlinarith
      have hmul : (k + j + 1) * ((2 * k + d) ^ (j + 1) * (2 * k).choose k) ≤
          (k + j + 1) * ((k + d) ^ (j + 1) * (2 * k + j + 1).choose k) := by
        calc (k + j + 1) * ((2 * k + d) ^ (j + 1) * (2 * k).choose k)
            = ((2 * k + d) * (k + j + 1)) * ((2 * k + d) ^ j * (2 * k).choose k) := by
                rw [pow_succ]; ring
          _ ≤ ((k + d) * (2 * k + j + 1)) * ((k + d) ^ j * (2 * k + j).choose k) :=
                Nat.mul_le_mul hstep hih
          _ = (k + d) ^ (j + 1) * ((2 * k + j + 1) * (2 * k + j).choose k) := by
                rw [pow_succ]; ring
          _ = (k + d) ^ (j + 1) * ((k + j + 1) * (2 * k + j + 1).choose k) := by rw [← hrec]
          _ = (k + j + 1) * ((k + d) ^ (j + 1) * (2 * k + j + 1).choose k) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
  exact haux d (le_refl d)

/-! ### Section 2: Elementary prime-counting and binomial upper bounds -/

private def pCount (x : ℕ) : ℕ := ((Finset.range (x + 1)).filter Nat.Prime).card

private lemma pCount_le_mod6 (x : ℕ) : pCount x ≤ x / 3 + 2 := by
  unfold pCount
  let S := (Finset.range (x + 1)).filter (fun n => 5 ≤ n ∧ (n % 6 = 1 ∨ n % 6 = 5))
  have hsub : (Finset.range (x + 1)).filter Nat.Prime ⊆ insert 2 (insert 3 S) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_range]
    by_cases h2 : p = 2
    · left; exact h2
    · by_cases h3 : p = 3
      · right; left; exact h3
      · right; right
        have hge5 : 5 ≤ p := by
          have := hp.2.two_le
          have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
          omega
        have hnot2 : p % 2 ≠ 0 := fun h =>
          h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).1 (Nat.dvd_of_mod_eq_zero h)).symm
        have hnot3 : p % 3 ≠ 0 := fun h =>
          h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.2).1 (Nat.dvd_of_mod_eq_zero h)).symm
        exact ⟨hp.1, hge5, by omega⟩
  have hcard_S : S.card ≤ x / 3 := by
    let f : ℕ → ℕ := fun n => if n % 6 = 5 then 2 * (n / 6) else 2 * (n / 6) - 1
    have hinj : Set.InjOn f (↑S) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at ha hb
      dsimp only [f] at hab
      split_ifs at hab <;> omega
    have hmaps : S.image f ⊆ Finset.range (x / 3) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      simp only [S, Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_range]
      dsimp only [f]
      split_ifs <;> omega
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (x / 3)).card := Finset.card_le_card hmaps
      _ = x / 3 := Finset.card_range _
  calc ((Finset.range (x + 1)).filter Nat.Prime).card
      ≤ (insert 2 (insert 3 S)).card := Finset.card_le_card hsub
    _ ≤ S.card + 2 := by
        calc (insert 2 (insert 3 S)).card ≤ (insert 3 S).card + 1 := Finset.card_insert_le _ _
          _ ≤ (S.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = S.card + 2 := by ring
    _ ≤ x / 3 + 2 := by omega

private lemma pCount_le_mod30 (x : ℕ) : pCount x ≤ (x / 30 + 1) * 8 + 3 := by
  unfold pCount
  let S := (Finset.range ((x / 30 + 1) * 30)).filter (fun n => Nat.Coprime n 30)
  have hsub : (Finset.range (x + 1)).filter Nat.Prime ⊆ insert 2 (insert 3 (insert 5 S)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_insert, S, Finset.mem_filter, Finset.mem_range]
    by_cases h2 : p = 2
    · left; exact h2
    · by_cases h3 : p = 3
      · right; left; exact h3
      · by_cases h5 : p = 5
        · right; right; left; exact h5
        · right; right; right
          refine ⟨by omega, ?_⟩
          rw [Nat.Prime.coprime_iff_not_dvd hp.2]
          intro hdvd
          have h30 : p ∣ 2 * 3 * 5 := hdvd
          rcases hp.2.dvd_mul.1 h30 with h23 | h5'
          · rcases hp.2.dvd_mul.1 h23 with h2' | h3'
            · exact h2 ((Nat.prime_dvd_prime_iff_eq hp.2 Nat.prime_two).1 h2')
            · exact h3 ((Nat.prime_dvd_prime_iff_eq hp.2 Nat.prime_three).1 h3')
          · exact h5 ((Nat.prime_dvd_prime_iff_eq hp.2 Nat.prime_five).1 h5')
  have hcard_S : ∀ q : ℕ, ((Finset.range (q * 30)).filter (fun n => Nat.Coprime n 30)).card = q * 8 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.range ((q + 1) * 30) = Finset.range (q * 30) ∪ Finset.Ico (q * 30) ((q + 1) * 30) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (q * 30)) (Finset.Ico (q * 30) ((q + 1) * 30)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.filter_union,
          Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
      have hblock : ((Finset.Ico (q * 30) ((q + 1) * 30)).filter (fun n => Nat.Coprime n 30)).card =
          ((Finset.range 30).filter (fun r => Nat.Coprime r 30)).card := by
        refine Finset.card_bij (fun n _ => n - q * 30) ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
          refine ⟨by omega, ?_⟩
          have heq : n = (n - q * 30) + q * 30 := by omega
          rw [heq] at hn
          simpa [Nat.coprime_add_mul_left_left] using hn.2
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
          omega
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          refine ⟨r + q * 30, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          simpa [Nat.coprime_add_mul_left_left] using hr.2
      rw [hblock]
      have h8 : ((Finset.range 30).filter (fun r => Nat.Coprime r 30)).card = 8 := by decide
      rw [h8]; ring
  calc ((Finset.range (x + 1)).filter Nat.Prime).card
      ≤ (insert 2 (insert 3 (insert 5 S))).card := Finset.card_le_card hsub
    _ ≤ S.card + 3 := by
        calc (insert 2 (insert 3 (insert 5 S))).card
            ≤ (insert 3 (insert 5 S)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ((insert 5 S).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ ((S.card + 1) + 1) + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
          _ = S.card + 3 := by ring
    _ = (x / 30 + 1) * 8 + 3 := by rw [hcard_S]

private lemma pCount_lt_half {k : ℕ} (hk : 9 ≤ k) : 2 * pCount k < k := by
  have h := pCount_le_mod6 k
  by_cases h15 : 15 ≤ k
  · omega
  · interval_cases k <;> decide

private lemma pCount_mono {a b : ℕ} (h : a ≤ b) : pCount a ≤ pCount b := by
  unfold pCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

private lemma pCount_52 : pCount 52 = 15 := by decide
private lemma pCount_58 : pCount 58 = 16 := by decide
private lemma pCount_66 : pCount 66 = 18 := by decide
private lemma pCount_78 : pCount 78 = 21 := by decide
private lemma pCount_96 : pCount 96 = 24 := by decide
private lemma pCount_add_Ioc {a b : ℕ} (hab : a ≤ b) :
    pCount b = pCount a + ((Finset.Ioc a b).filter Nat.Prime).card := by
  unfold pCount
  have hdisj : Disjoint ((Finset.range (a + 1)).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · intro ⟨h1, h2⟩
    by_cases hpa : p ≤ a
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, h2⟩

private lemma pCount_130 : pCount 130 = 31 := by
  rw [pCount_add_Ioc (a := 96) (by omega), pCount_96]
  have : ((Finset.Ioc 96 130).filter Nat.Prime).card = 7 := by decide
  omega

private lemma pCount_148 : pCount 148 = 34 := by
  rw [pCount_add_Ioc (a := 130) (by omega), pCount_130]
  have : ((Finset.Ioc 130 148).filter Nat.Prime).card = 3 := by decide
  omega

private lemma pCount_165_le : pCount 165 ≤ 43 := by
  rw [pCount_add_Ioc (a := 148) (by omega), pCount_148]
  have hsub : (Finset.Ioc 148 165).filter Nat.Prime ⊆ (Finset.Ioc 148 165).filter (fun n => n % 2 = 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_contra h
    have h2 : 2 ∣ p := by omega
    have := hp.2.eq_one_or_self_of_dvd 2 h2
    omega
  have hcard : ((Finset.Ioc 148 165).filter (fun n => n % 2 = 1)).card = 9 := by decide
  have := Finset.card_le_card hsub
  omega

private lemma pCount_lt_third {k : ℕ} (hk : 46 ≤ k) : 3 * pCount k < k := by
  have h := pCount_le_mod30 k
  by_cases h166 : 166 ≤ k
  · omega
  · by_cases c1 : k ≤ 52
    · have := pCount_mono c1; rw [pCount_52] at this; omega
    · by_cases c2 : k ≤ 58
      · have := pCount_mono c2; rw [pCount_58] at this; omega
      · by_cases c3 : k ≤ 66
        · have := pCount_mono c3; rw [pCount_66] at this; omega
        · by_cases c4 : k ≤ 78
          · have := pCount_mono c4; rw [pCount_78] at this; omega
          · by_cases c5 : k ≤ 96
            · have := pCount_mono c5; rw [pCount_96] at this; omega
            · by_cases c6 : k ≤ 130
              · have := pCount_mono c6; rw [pCount_130] at this; omega
              · have := pCount_mono (show k ≤ 165 by omega); have := pCount_165_le; omega

private lemma choose_le_pow_pCount {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) :
    n.choose k ≤ n ^ pCount k := by
  have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hprod : n.choose k = ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hpos).symm
  rw [hprod]
  have hsub : (n.choose k).primeFactors ⊆ (Finset.range (k + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hsmall p hp; omega), Nat.prime_of_mem_primeFactors hp⟩
  calc ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p
      ≤ ∏ _p ∈ (n.choose k).primeFactors, n := by
          apply Finset.prod_le_prod
          intro p _
          exact Nat.pow_factorization_choose_le hn
    _ = n ^ (n.choose k).primeFactors.card := by simp
    _ ≤ n ^ pCount k := Nat.pow_le_pow_right hn (Finset.card_le_card hsub)

private lemma choose_le_pow_mul_four_pow {n k B : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (hB : ∀ p ∈ (n.choose k).primeFactors, Nat.sqrt n < p → p ≤ B) :
    n.choose k ≤ n ^ pCount (Nat.sqrt n) * 4 ^ B := by
  have hpos : n.choose k ≠ 0 := (Nat.choose_pos hkn).ne'
  have hprod : n.choose k = ∏ p ∈ (n.choose k).primeFactors, p ^ (n.choose k).factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hpos).symm
  rw [hprod]
  let S1 := (n.choose k).primeFactors.filter (· ≤ Nat.sqrt n)
  let S2 := (n.choose k).primeFactors.filter (Nat.sqrt n < ·)
  have hnot : (n.choose k).primeFactors.filter (fun p => ¬ p ≤ Nat.sqrt n) = S2 := by
    ext p; simp only [S2, Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [← Finset.prod_filter_mul_prod_filter_not (n.choose k).primeFactors (· ≤ Nat.sqrt n), hnot]
  have h1 : ∏ p ∈ S1, p ^ (n.choose k).factorization p ≤ n ^ pCount (Nat.sqrt n) := by
    have hsub : S1 ⊆ (Finset.range (Nat.sqrt n + 1)).filter Nat.Prime := by
      intro p hp
      simp only [S1, Finset.mem_filter] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.prime_of_mem_primeFactors hp.1⟩
    calc ∏ p ∈ S1, p ^ (n.choose k).factorization p
        ≤ ∏ _p ∈ S1, n := by
            apply Finset.prod_le_prod
            intro p _
            exact Nat.pow_factorization_choose_le hn
      _ = n ^ S1.card := by simp
      _ ≤ n ^ pCount (Nat.sqrt n) := Nat.pow_le_pow_right hn (Finset.card_le_card hsub)
  have h2 : ∏ p ∈ S2, p ^ (n.choose k).factorization p ≤ 4 ^ B := by
    have hsub : S2 ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
      intro p hp
      simp only [S2, Finset.mem_filter] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hB p hp.1 hp.2; omega),
        Nat.prime_of_mem_primeFactors hp.1⟩
    have hle_p : ∏ p ∈ S2, p ^ (n.choose k).factorization p ≤ ∏ p ∈ S2, p := by
      apply Finset.prod_le_prod
      intro p hp
      simp only [S2, Finset.mem_filter] at hp
      have hp_gt : n < p ^ 2 := by
        have hge : Nat.sqrt n + 1 ≤ p := hp.2
        have hsq : n < (Nat.sqrt n + 1) ^ 2 := by
          have := Nat.lt_succ_sqrt n
          rw [sq]; exact this
        calc n < (Nat.sqrt n + 1) ^ 2 := hsq
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hge 2
      have hfac := Nat.factorization_choose_le_one (k := k) hp_gt
      have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp.1).one_le
      calc p ^ (n.choose k).factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hp_pos hfac
        _ = p := pow_one p
    have hle_prim : ∏ p ∈ S2, p ≤ primorial B := by
      have hpeq : primorial B = ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p := rfl
      rw [hpeq]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => (Finset.mem_filter.1 hp).2.one_le)
    exact (hle_p.trans hle_prim).trans (primorial_le_four_pow B)
  exact Nat.mul_le_mul h1 h2

/-! ### Section 3: Analytic proofs for large n and large k -/

private lemma sylvester_schur_of_sq_le {k m : ℕ} (hk : 9 ≤ k) (hm : m ≥ k + 1)
    (hsq : k ^ 2 ≤ m + k - 1) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  set n := m + k - 1
  have hn_pos : 0 < n := by omega
  have hkn : k ≤ n := by omega
  by_contra hnone
  have hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k := by
    intro p hp
    by_contra hgt
    push Not at hgt
    exact hnone (exists_not_smooth_of_prime_dvd_choose (by omega) hm
      (Nat.prime_of_mem_primeFactors hp) hgt (Nat.dvd_of_mem_primeFactors hp))
  have hub := choose_le_pow_pCount hn_pos hkn hsmall
  have hlb := pow_le_pow_mul_choose n k hkn
  have hlt : 2 * pCount k < k := pCount_lt_half hk
  have h1 : n ^ (2 * k) ≤ (k ^ 2) ^ k * (n.choose k) ^ 2 := by
    have := Nat.pow_le_pow_left hlb 2
    calc n ^ (2 * k) = (n ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      _ ≤ (k ^ k * n.choose k) ^ 2 := this
      _ = (k ^ 2) ^ k * (n.choose k) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have h2 : (k ^ 2) ^ k * (n.choose k) ^ 2 ≤ n ^ k * n ^ (2 * pCount k) := by
    apply Nat.mul_le_mul (Nat.pow_le_pow_left hsq k)
    calc (n.choose k) ^ 2 ≤ (n ^ pCount k) ^ 2 := Nat.pow_le_pow_left hub 2
      _ = n ^ (2 * pCount k) := by rw [← pow_mul, mul_comm]
  have h3 : n ^ (2 * k) ≤ n ^ (k + 2 * pCount k) := by
    rw [pow_add]; exact h1.trans h2
  have hn_gt1 : 1 < n := by omega
  have h4 : 2 * k ≤ k + 2 * pCount k := (Nat.pow_le_pow_iff_right hn_gt1).1 h3
  omega

private lemma sylvester_schur_of_cube_le_sq {k m : ℕ} (hk : 46 ≤ k) (hm : m ≥ k + 1)
    (hcube : k ^ 3 ≤ (m + k - 1) ^ 2) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  set n := m + k - 1
  have hn_pos : 0 < n := by omega
  have hkn : k ≤ n := by omega
  by_contra hnone
  have hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k := by
    intro p hp
    by_contra hgt
    push Not at hgt
    exact hnone (exists_not_smooth_of_prime_dvd_choose (by omega) hm
      (Nat.prime_of_mem_primeFactors hp) hgt (Nat.dvd_of_mem_primeFactors hp))
  have hub := choose_le_pow_pCount hn_pos hkn hsmall
  have hlb := pow_le_pow_mul_choose n k hkn
  have hlt : 3 * pCount k < k := pCount_lt_third hk
  have h1 : n ^ (3 * k) ≤ (k ^ 3) ^ k * (n.choose k) ^ 3 := by
    have := Nat.pow_le_pow_left hlb 3
    calc n ^ (3 * k) = (n ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ (k ^ k * n.choose k) ^ 3 := this
      _ = (k ^ 3) ^ k * (n.choose k) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 3]
  have h2 : (k ^ 3) ^ k * (n.choose k) ^ 3 ≤ n ^ (2 * k) * n ^ (3 * pCount k) := by
    apply Nat.mul_le_mul
    · calc (k ^ 3) ^ k ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left hcube k
        _ = n ^ (2 * k) := by rw [← pow_mul]
    · calc (n.choose k) ^ 3 ≤ (n ^ pCount k) ^ 3 := Nat.pow_le_pow_left hub 3
        _ = n ^ (3 * pCount k) := by rw [← pow_mul, mul_comm]
  have h3 : n ^ (3 * k) ≤ n ^ (2 * k + 3 * pCount k) := by
    rw [pow_add]; exact h1.trans h2
  have hn_gt1 : 1 < n := by omega
  have h4 : 3 * k ≤ 2 * k + 3 * pCount k := (Nat.pow_le_pow_iff_right hn_gt1).1 h3
  omega

-- Elementary log upper/lower bounds
private lemma log_two_le_07 : Real.log 2 ≤ (7 / 10 : ℝ) := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma log_two_ge_069 : (69 / 100 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound (x := (69 / 100 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 5, (69 / 100 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(69 / 100 : ℝ)| ^ 5 * ((5 + 1 : ℕ) / ((5 : ℕ).factorial * (5 : ℕ))) ≤ 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

private lemma log_ub4 {x : ℝ} (hx : 0 < x) : Real.log x ≤ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) + 44 / 10 := by
  have hpos : 0 < x ^ (1 / 4 : ℝ) / 8 := by positivity
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' (by norm_num), Real.log_rpow hx] at h1
  have hlog8 : Real.log 8 ≤ 21 / 10 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [log_two_le_07]
  linarith

private lemma log_ub8 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * x ^ (1 / 8 : ℝ) + 32 / 10 := by
  have hpos : 0 < x ^ (1 / 8 : ℝ) / 4 := by positivity
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (Real.rpow_pos_of_pos hx _).ne' (by norm_num), Real.log_rpow hx] at h1
  have hlog4 : Real.log 4 ≤ 14 / 10 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_le_07]
  linarith

private lemma log_pCount_sqrt_le {n : ℕ} (hn : 2 ≤ n) :
    (pCount (Nat.sqrt n) : ℝ) * Real.log (n : ℝ) ≤ (Real.sqrt (n : ℝ) / 3 + 2) * Real.log (n : ℝ) := by
  have h1 : (pCount (Nat.sqrt n) : ℝ) ≤ Real.sqrt (n : ℝ) / 3 + 2 := by
    have hpc : (pCount (Nat.sqrt n) : ℝ) ≤ ((Nat.sqrt n / 3 : ℕ) : ℝ) + 2 := by
      exact_mod_cast pCount_le_mod6 (Nat.sqrt n)
    have hdiv : ((Nat.sqrt n / 3 : ℕ) : ℝ) ≤ (Nat.sqrt n : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (Nat.sqrt n) 3
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact mul_le_mul_of_nonneg_right h1 hlog_nn

private lemma log_12_div_7_ge : (53 / 100 : ℝ) ≤ Real.log (12 / 7 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound (x := (53 / 100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 4, (53 / 100 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(53 / 100 : ℝ)| ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) ≤ 12 / 7 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

private lemma log_31_div_21_ge : (38 / 100 : ℝ) ≤ Real.log (31 / 21 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound (x := (38 / 100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 4, (38 / 100 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(38 / 100 : ℝ)| ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) ≤ 31 / 21 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

private lemma log_5_div_4_ge : (22 / 100 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound (x := (22 / 100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum : (∑ m ∈ Finset.range 4, (22 / 100 : ℝ) ^ m / (m.factorial : ℝ)) +
      |(22 / 100 : ℝ)| ^ 4 * ((4 + 1 : ℕ) / ((4 : ℕ).factorial * (4 : ℕ))) ≤ 5 / 4 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [h.2]

private lemma rpow_quarter_le {x c : ℝ} (_hx : 0 ≤ x) (hc : 0 ≤ c) (h : c ^ 4 ≤ x) :
    c ≤ x ^ (1 / 4 : ℝ) := by
  have h1 : (c ^ 4) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc] at h1
  norm_num at h1
  exact h1

private lemma rpow_le_of_pow_le {x y : ℝ} (a b : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (h : x ^ a ≤ y ^ b) : x ^ ((a : ℝ) / (b : ℝ)) ≤ y := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have h1 : (x ^ a) ^ (1 / (b : ℝ)) ≤ (y ^ b) ^ (1 / (b : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast, ← Real.rpow_mul hy] at h1
  have hb1 : (b : ℝ) * (1 / (b : ℝ)) = 1 := mul_one_div_cancel hbR.ne'
  rw [hb1, Real.rpow_one, mul_one_div] at h1
  exact h1

private lemma sublinear_bound_4 {k : ℝ} {M c : ℝ} (hk : 700 ≤ k) (hM : 2 ≤ M)
    (hcoef : (M ^ (3 / 4 : ℝ) / 6) / (700 : ℝ) ^ (1 / 4 : ℝ) +
             (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ) +
             (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ) +
             142 / (10 * 700 : ℝ) < c) :
    (Real.sqrt (M * k) / 3 + 2) * ((1 / 2 : ℝ) * (M * k) ^ (1 / 4 : ℝ) + 44 / 10) +
    ((1 / 2 : ℝ) * (2 * k + 1) ^ (1 / 4 : ℝ) + 44 / 10) + 1 < c * k := by
  have hk_pos : 0 < k := by linarith
  have hM_pos : 0 < M := by linarith
  have hsq : Real.sqrt (M * k) = M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hM_pos.le hk_pos.le]
  have hq : (M * k) ^ (1 / 4 : ℝ) = M ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) :=
    Real.mul_rpow hM_pos.le hk_pos.le
  have h2k1 : (2 * k + 1) ^ (1 / 4 : ℝ) ≤ (21 / 10 : ℝ) ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hk_pos.le]
    apply Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hk14 : (700 : ℝ) ^ (1 / 4 : ℝ) ≤ k ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hk (by norm_num)
  have hk12 : (700 : ℝ) ^ (1 / 2 : ℝ) ≤ k ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hk (by norm_num)
  have hk34 : (700 : ℝ) ^ (3 / 4 : ℝ) ≤ k ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hk (by norm_num)
  have ht34 : k ^ (3 / 4 : ℝ) ≤ k / (700 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc k ^ (3 / 4 : ℝ) * (700 : ℝ) ^ (1 / 4 : ℝ)
        ≤ k ^ (3 / 4 : ℝ) * k ^ (1 / 4 : ℝ) := by gcongr
      _ = k := by rw [← Real.rpow_add hk_pos]; norm_num
  have ht12 : k ^ (1 / 2 : ℝ) ≤ k / (700 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc k ^ (1 / 2 : ℝ) * (700 : ℝ) ^ (1 / 2 : ℝ)
        ≤ k ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) := by gcongr
      _ = k := by rw [← Real.rpow_add hk_pos]; norm_num
  have ht14 : k ^ (1 / 4 : ℝ) ≤ k / (700 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    calc k ^ (1 / 4 : ℝ) * (700 : ℝ) ^ (3 / 4 : ℝ)
        ≤ k ^ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) := by gcongr
      _ = k := by rw [← Real.rpow_add hk_pos]; norm_num
  have hM34 : M ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ) = M ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hk34_eq : k ^ (1 / 2 : ℝ) * k ^ (1 / 4 : ℝ) = k ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hk_pos]; norm_num
  rw [hsq, hq]
  have h1 : (M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) / 3 + 2) *
      ((1 / 2 : ℝ) * (M ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ)) + 44 / 10) +
      ((1 / 2 : ℝ) * (2 * k + 1) ^ (1 / 4 : ℝ) + 44 / 10) + 1 ≤
      (M ^ (3 / 4 : ℝ) / 6) * k ^ (3 / 4 : ℝ) +
      (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) +
      (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) * k ^ (1 / 4 : ℝ) + 142 / 10 := by
    have hexp : (M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) / 3 + 2) *
        ((1 / 2 : ℝ) * (M ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ)) + 44 / 10) =
        (M ^ (1 / 2 : ℝ) * M ^ (1 / 4 : ℝ)) * (k ^ (1 / 2 : ℝ) * k ^ (1 / 4 : ℝ)) / 6 +
        (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) +
        M ^ (1 / 4 : ℝ) * k ^ (1 / 4 : ℝ) + 88 / 10 := by ring
    rw [hexp, hM34, hk34_eq]
    linarith [h2k1]
  have h2 : (M ^ (3 / 4 : ℝ) / 6) * k ^ (3 / 4 : ℝ) +
      (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) +
      (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) * k ^ (1 / 4 : ℝ) + 142 / 10 ≤
      ((M ^ (3 / 4 : ℝ) / 6) / (700 : ℝ) ^ (1 / 4 : ℝ) +
       (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ) +
       (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ) +
       142 / (10 * 700 : ℝ)) * k := by
    have hconst : (142 / 10 : ℝ) ≤ (142 / (10 * 700 : ℝ)) * k := by linarith
    have ha1 : (M ^ (3 / 4 : ℝ) / 6) * k ^ (3 / 4 : ℝ) ≤ ((M ^ (3 / 4 : ℝ) / 6) / (700 : ℝ) ^ (1 / 4 : ℝ)) * k := by
      calc (M ^ (3 / 4 : ℝ) / 6) * k ^ (3 / 4 : ℝ)
          ≤ (M ^ (3 / 4 : ℝ) / 6) * (k / (700 : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = ((M ^ (3 / 4 : ℝ) / 6) / (700 : ℝ) ^ (1 / 4 : ℝ)) * k := by ring
    have ha2 : (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ) ≤
        ((44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ)) * k := by
      calc (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) * k ^ (1 / 2 : ℝ)
          ≤ (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) * (k / (700 : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = ((44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ)) * k := by ring
    have ha3 : (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) * k ^ (1 / 4 : ℝ) ≤
        ((M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ)) * k := by
      calc (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) * k ^ (1 / 4 : ℝ)
          ≤ (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) * (k / (700 : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
        _ = ((M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ)) * k := by ring
    linarith
  have h3 : ((M ^ (3 / 4 : ℝ) / 6) / (700 : ℝ) ^ (1 / 4 : ℝ) +
      (44 / 30 : ℝ) * M ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ) +
      (M ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ) +
      142 / (10 * 700 : ℝ)) * k < c * k := by nlinarith
  linarith

private lemma pow700_14 : (514 / 100 : ℝ) ≤ (700 : ℝ) ^ (1 / 4 : ℝ) := by
  apply rpow_quarter_le (by norm_num) (by norm_num); norm_num

private lemma pow700_12 : (2645 / 100 : ℝ) ≤ (700 : ℝ) ^ (1 / 2 : ℝ) := by
  have h1 : ((2645 / 100 : ℝ) ^ 2) ^ (1 / 2 : ℝ) ≤ (700 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
  norm_num at h1; linarith

private lemma pow700_34 : (136 : ℝ) ≤ (700 : ℝ) ^ (3 / 4 : ℝ) := by
  have h : (136 : ℝ) ^ 4 ≤ (700 : ℝ) ^ 3 := by norm_num
  have h1 : ((136 : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ ((700 : ℝ) ^ 3) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
  norm_num at h1; exact h1

private lemma pow21_14 : (21 / 10 : ℝ) ^ (1 / 4 : ℝ) ≤ 121 / 100 :=
  by simpa using rpow_le_of_pow_le 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma log_ub_choose {n k B : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n)
    (hB : ∀ p ∈ (n.choose k).primeFactors, Nat.sqrt n < p → p ≤ B) :
    Real.log (n.choose k : ℝ) ≤ (Real.sqrt (n : ℝ) / 3 + 2) * Real.log (n : ℝ) + (B : ℝ) * Real.log 4 := by
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hub := choose_le_pow_mul_four_pow (by omega) hkn hB
  have hlog := Real.log_le_log hch_pos (by exact_mod_cast hub : (n.choose k : ℝ) ≤ (n : ℝ) ^ pCount (Nat.sqrt n) * 4 ^ B)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  linarith [log_pCount_sqrt_le hn]

private lemma log_lb_choose_step {n k d : ℕ} (hk : 1 ≤ k) (hd : 2 * k + d ≤ n) :
    (k : ℝ) * Real.log 4 + (d : ℝ) * Real.log (((2 * k + d : ℕ) : ℝ) / ((k + d : ℕ) : ℝ)) -
    Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ Real.log (n.choose k : ℝ) := by
  have hkn : k ≤ n := by omega
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hmono : (2 * k + d).choose k ≤ n.choose k := Nat.choose_le_choose k hd
  have hstep := choose_step_ratio k d
  have hcb := four_pow_le_mul_centralBinom k
  have hcomb : (2 * k + d) ^ d * 4 ^ k ≤ (2 * k + 1) * (k + d) ^ d * n.choose k := by
    calc (2 * k + d) ^ d * 4 ^ k
        ≤ (2 * k + d) ^ d * ((2 * k + 1) * (2 * k).choose k) := Nat.mul_le_mul_left _ hcb
      _ = (2 * k + 1) * ((2 * k + d) ^ d * (2 * k).choose k) := by ring
      _ ≤ (2 * k + 1) * ((k + d) ^ d * (2 * k + d).choose k) := Nat.mul_le_mul_left _ hstep
      _ ≤ (2 * k + 1) * ((k + d) ^ d * n.choose k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
      _ = (2 * k + 1) * (k + d) ^ d * n.choose k := by ring
  have hcombR : (((2 * k + d : ℕ) : ℝ) ^ d) * (4 : ℝ) ^ k ≤
      ((2 * k + 1 : ℕ) : ℝ) * (((k + d : ℕ) : ℝ) ^ d) * (n.choose k : ℝ) := by exact_mod_cast hcomb
  have hlog := Real.log_le_log (by positivity) hcombR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) hch_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hlog
  rw [Real.log_div (by positivity) (by positivity)]
  linarith

private lemma large_k_region1 {k n : ℕ} (hk : 700 ≤ k) (hn_ge : 2 * k ≤ n) (hR1 : 5 * n ≤ 12 * k)
    (hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) : False := by
  have hkR_ge : (700 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hB : ∀ p ∈ (n.choose k).primeFactors, Nat.sqrt n < p → p ≤ n / 3 := by
    intro p hp hgt
    have hp_le_k := hsmall p hp
    have hp_ne2 : p ≠ 2 := by
      have : 2 ≤ Nat.sqrt n := by rw [Nat.le_sqrt]; omega
      omega
    by_contra hbig
    have h3p : n < 3 * p := by omega
    have h0 := Nat.factorization_choose_of_lt_three_mul hp_ne2 hp_le_k (by omega : p ≤ n - k) h3p
    have hne0 := Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])
    exact hne0 h0
  have hub := log_ub_choose (by omega) (by omega) hB
  have hlb := log_lb_choose_step (n := n) (k := k) (d := 0) (by omega) (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hlb
  have hn_le : (n : ℝ) ≤ (12 / 5 : ℝ) * (k : ℝ) := by
    have : (5 : ℝ) * (n : ℝ) ≤ 12 * (k : ℝ) := by exact_mod_cast hR1
    linarith
  have hB_le : ((n / 3 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * (k : ℝ) := by
    have h1 : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self n 3
    linarith
  have hlog4_ge : (138 / 100 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [log_two_ge_069]
  have hdiff : (276 / 1000 : ℝ) * (k : ℝ) ≤ ((k : ℝ) - ((n / 3 : ℕ) : ℝ)) * Real.log 4 := by nlinarith
  have hM14 : (12 / 5 : ℝ) ^ (1 / 4 : ℝ) ≤ 125 / 100 :=
    by simpa using rpow_le_of_pow_le 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM12 : (12 / 5 : ℝ) ^ (1 / 2 : ℝ) ≤ 155 / 100 :=
    by simpa using rpow_le_of_pow_le 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM34 : (12 / 5 : ℝ) ^ (3 / 4 : ℝ) ≤ 193 / 100 :=
    by simpa using rpow_le_of_pow_le 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h700_14 := pow700_14
  have h700_12 := pow700_12
  have h700_34 := pow700_34
  have h21_14 := pow21_14
  have hsub := sublinear_bound_4 (k := (k : ℝ)) (M := (12 / 5 : ℝ)) (c := (276 / 1000 : ℝ))
    hkR_ge (by norm_num) (by
      have hd1 : (12 / 5 : ℝ) ^ (3 / 4 : ℝ) / 6 / (700 : ℝ) ^ (1 / 4 : ℝ) ≤ (193 / 100 : ℝ) / 6 / (514 / 100 : ℝ) := by gcongr
      have hd2 : (44 / 30 : ℝ) * (12 / 5 : ℝ) ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ) ≤ (44 / 30 : ℝ) * (155 / 100 : ℝ) / (2645 / 100 : ℝ) := by gcongr
      have hd3 : ((12 / 5 : ℝ) ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ) ≤
          ((125 / 100 : ℝ) + (121 / 100 : ℝ) / 2) / (136 : ℝ) := by gcongr
      linarith)
  have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((12 / 5 : ℝ) * (k : ℝ)) := Real.sqrt_le_sqrt hn_le
  have h2 : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * ((12 / 5 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10 :=
    (log_ub4 hnR_pos).trans (by gcongr)
  have h3 : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (2 * (k : ℝ) + 1) ^ (1 / 4 : ℝ) + 44 / 10 := by
    have h := log_ub4 (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) by positivity)
    push_cast at h ⊢; exact h
  have hmul : (Real.sqrt (n : ℝ) / 3 + 2) * Real.log (n : ℝ) ≤
      (Real.sqrt ((12 / 5 : ℝ) * (k : ℝ)) / 3 + 2) * ((1 / 2 : ℝ) * ((12 / 5 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10) := by
    apply mul_le_mul (by linarith) h2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  linarith

private lemma large_k_region2 {k n : ℕ} (hk : 700 ≤ k) (hR1 : 12 * k < 5 * n) (hR2 : 10 * n ≤ 31 * k)
    (hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) : False := by
  have hkR_ge : (700 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hub := log_ub_choose (B := k) (by omega) (by omega) (fun p hp _ => hsmall p hp)
  set d := 2 * k / 5
  have hlb := log_lb_choose_step (n := n) (k := k) (d := d) (by omega) (by omega)
  have hd_ge : (2 / 5 : ℝ) * (k : ℝ) - 1 ≤ (d : ℝ) := by
    have : 2 * k ≤ 5 * d + 4 := by omega
    have hR : 2 * (k : ℝ) ≤ 5 * (d : ℝ) + 4 := by exact_mod_cast this
    linarith
  have hratio : (12 / 7 : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) / ((k + d : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : 12 * (k + d) ≤ (2 * k + d) * 7 := by omega
    exact_mod_cast this
  have hlog_r : (53 / 100 : ℝ) ≤ Real.log (((2 * k + d : ℕ) : ℝ) / ((k + d : ℕ) : ℝ)) :=
    log_12_div_7_ge.trans (Real.log_le_log (by norm_num) hratio)
  have hdlb : (212 / 1000 : ℝ) * (k : ℝ) - 1 ≤ (d : ℝ) * Real.log (((2 * k + d : ℕ) : ℝ) / ((k + d : ℕ) : ℝ)) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hn_le : (n : ℝ) ≤ (31 / 10 : ℝ) * (k : ℝ) := by
    have : (10 : ℝ) * (n : ℝ) ≤ 31 * (k : ℝ) := by exact_mod_cast hR2
    linarith
  have hM14 : (31 / 10 : ℝ) ^ (1 / 4 : ℝ) ≤ 133 / 100 :=
    by simpa using rpow_le_of_pow_le 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM12 : (31 / 10 : ℝ) ^ (1 / 2 : ℝ) ≤ 177 / 100 :=
    by simpa using rpow_le_of_pow_le 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM34 : (31 / 10 : ℝ) ^ (3 / 4 : ℝ) ≤ 234 / 100 :=
    by simpa using rpow_le_of_pow_le 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h700_14 := pow700_14
  have h700_12 := pow700_12
  have h700_34 := pow700_34
  have h21_14 := pow21_14
  have hsub := sublinear_bound_4 (k := (k : ℝ)) (M := (31 / 10 : ℝ)) (c := (212 / 1000 : ℝ))
    hkR_ge (by norm_num) (by
      have hd1 : (31 / 10 : ℝ) ^ (3 / 4 : ℝ) / 6 / (700 : ℝ) ^ (1 / 4 : ℝ) ≤ (234 / 100 : ℝ) / 6 / (514 / 100 : ℝ) := by gcongr
      have hd2 : (44 / 30 : ℝ) * (31 / 10 : ℝ) ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ) ≤ (44 / 30 : ℝ) * (177 / 100 : ℝ) / (2645 / 100 : ℝ) := by gcongr
      have hd3 : ((31 / 10 : ℝ) ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ) ≤
          ((133 / 100 : ℝ) + (121 / 100 : ℝ) / 2) / (136 : ℝ) := by gcongr
      linarith)
  have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((31 / 10 : ℝ) * (k : ℝ)) := Real.sqrt_le_sqrt hn_le
  have h2 : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * ((31 / 10 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10 :=
    (log_ub4 hnR_pos).trans (by gcongr)
  have h3 : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (2 * (k : ℝ) + 1) ^ (1 / 4 : ℝ) + 44 / 10 := by
    have h := log_ub4 (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) by positivity)
    push_cast at h ⊢; exact h
  have hmul : (Real.sqrt (n : ℝ) / 3 + 2) * Real.log (n : ℝ) ≤
      (Real.sqrt ((31 / 10 : ℝ) * (k : ℝ)) / 3 + 2) * ((1 / 2 : ℝ) * ((31 / 10 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10) := by
    apply mul_le_mul (by linarith) h2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  linarith

private lemma large_k_region3 {k n : ℕ} (hk : 700 ≤ k) (hR2 : 31 * k < 10 * n) (hR3 : n ≤ 5 * k)
    (hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) : False := by
  have hkR_ge : (700 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hub := log_ub_choose (B := k) (by omega) (by omega) (fun p hp _ => hsmall p hp)
  set d := 11 * k / 10
  have hlb := log_lb_choose_step (n := n) (k := k) (d := d) (by omega) (by omega)
  have hd_ge : (11 / 10 : ℝ) * (k : ℝ) - 1 ≤ (d : ℝ) := by
    have : 11 * k ≤ 10 * d + 9 := by omega
    have hR : 11 * (k : ℝ) ≤ 10 * (d : ℝ) + 9 := by exact_mod_cast this
    linarith
  have hratio : (31 / 21 : ℝ) ≤ ((2 * k + d : ℕ) : ℝ) / ((k + d : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : 31 * (k + d) ≤ (2 * k + d) * 21 := by omega
    exact_mod_cast this
  have hlog_r : (38 / 100 : ℝ) ≤ Real.log (((2 * k + d : ℕ) : ℝ) / ((k + d : ℕ) : ℝ)) :=
    log_31_div_21_ge.trans (Real.log_le_log (by norm_num) hratio)
  have hdlb : (418 / 1000 : ℝ) * (k : ℝ) - 1 ≤ (d : ℝ) * Real.log (((2 * k + d : ℕ) : ℝ) / ((k + d : ℕ) : ℝ)) := by
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hn_le : (n : ℝ) ≤ (5 : ℝ) * (k : ℝ) := by exact_mod_cast hR3
  have hM14 : (5 : ℝ) ^ (1 / 4 : ℝ) ≤ 150 / 100 :=
    by simpa using rpow_le_of_pow_le 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM12 : (5 : ℝ) ^ (1 / 2 : ℝ) ≤ 224 / 100 :=
    by simpa using rpow_le_of_pow_le 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM34 : (5 : ℝ) ^ (3 / 4 : ℝ) ≤ 335 / 100 :=
    by simpa using rpow_le_of_pow_le 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h700_14 := pow700_14
  have h700_12 := pow700_12
  have h700_34 := pow700_34
  have h21_14 := pow21_14
  have hsub := sublinear_bound_4 (k := (k : ℝ)) (M := (5 : ℝ)) (c := (418 / 1000 : ℝ))
    hkR_ge (by norm_num) (by
      have hd1 : (5 : ℝ) ^ (3 / 4 : ℝ) / 6 / (700 : ℝ) ^ (1 / 4 : ℝ) ≤ (335 / 100 : ℝ) / 6 / (514 / 100 : ℝ) := by gcongr
      have hd2 : (44 / 30 : ℝ) * (5 : ℝ) ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ) ≤ (44 / 30 : ℝ) * (224 / 100 : ℝ) / (2645 / 100 : ℝ) := by gcongr
      have hd3 : ((5 : ℝ) ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ) ≤
          ((150 / 100 : ℝ) + (121 / 100 : ℝ) / 2) / (136 : ℝ) := by gcongr
      linarith)
  have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((5 : ℝ) * (k : ℝ)) := Real.sqrt_le_sqrt hn_le
  have h2 : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * ((5 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10 :=
    (log_ub4 hnR_pos).trans (by gcongr)
  have h3 : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (2 * (k : ℝ) + 1) ^ (1 / 4 : ℝ) + 44 / 10 := by
    have h := log_ub4 (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) by positivity)
    push_cast at h ⊢; exact h
  have hmul : (Real.sqrt (n : ℝ) / 3 + 2) * Real.log (n : ℝ) ≤
      (Real.sqrt ((5 : ℝ) * (k : ℝ)) / 3 + 2) * ((1 / 2 : ℝ) * ((5 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10) := by
    apply mul_le_mul (by linarith) h2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  linarith

private lemma large_k_region4 {k n : ℕ} (hk : 700 ≤ k) (hR3 : 5 * k < n) (hR4 : n ≤ 8 * k)
    (hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) : False := by
  have hkR_ge : (700 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hub := log_ub_choose (B := k) (by omega) (by omega) (fun p hp _ => hsmall p hp)
  have hlb := log_lb_choose_step (n := n) (k := k) (d := 3 * k) (by omega) (by omega)
  have hratio : (5 / 4 : ℝ) ≤ ((2 * k + 3 * k : ℕ) : ℝ) / ((k + 3 * k : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : 5 * (k + 3 * k) ≤ (2 * k + 3 * k) * 4 := by omega
    exact_mod_cast this
  have hlog_r : (22 / 100 : ℝ) ≤ Real.log (((2 * k + 3 * k : ℕ) : ℝ) / ((k + 3 * k : ℕ) : ℝ)) :=
    log_5_div_4_ge.trans (Real.log_le_log (by norm_num) hratio)
  have hdlb : (66 / 100 : ℝ) * (k : ℝ) ≤ ((3 * k : ℕ) : ℝ) * Real.log (((2 * k + 3 * k : ℕ) : ℝ) / ((k + 3 * k : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  have hn_le : (n : ℝ) ≤ (8 : ℝ) * (k : ℝ) := by exact_mod_cast hR4
  have hM14 : (8 : ℝ) ^ (1 / 4 : ℝ) ≤ 169 / 100 :=
    by simpa using rpow_le_of_pow_le 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM12 : (8 : ℝ) ^ (1 / 2 : ℝ) ≤ 283 / 100 :=
    by simpa using rpow_le_of_pow_le 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM34 : (8 : ℝ) ^ (3 / 4 : ℝ) ≤ 476 / 100 :=
    by simpa using rpow_le_of_pow_le 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h700_14 := pow700_14
  have h700_12 := pow700_12
  have h700_34 := pow700_34
  have h21_14 := pow21_14
  have hsub := sublinear_bound_4 (k := (k : ℝ)) (M := (8 : ℝ)) (c := (66 / 100 : ℝ))
    hkR_ge (by norm_num) (by
      have hd1 : (8 : ℝ) ^ (3 / 4 : ℝ) / 6 / (700 : ℝ) ^ (1 / 4 : ℝ) ≤ (476 / 100 : ℝ) / 6 / (514 / 100 : ℝ) := by gcongr
      have hd2 : (44 / 30 : ℝ) * (8 : ℝ) ^ (1 / 2 : ℝ) / (700 : ℝ) ^ (1 / 2 : ℝ) ≤ (44 / 30 : ℝ) * (283 / 100 : ℝ) / (2645 / 100 : ℝ) := by gcongr
      have hd3 : ((8 : ℝ) ^ (1 / 4 : ℝ) + (21 / 10 : ℝ) ^ (1 / 4 : ℝ) / 2) / (700 : ℝ) ^ (3 / 4 : ℝ) ≤
          ((169 / 100 : ℝ) + (121 / 100 : ℝ) / 2) / (136 : ℝ) := by gcongr
      linarith)
  have h1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((8 : ℝ) * (k : ℝ)) := Real.sqrt_le_sqrt hn_le
  have h2 : Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * ((8 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10 :=
    (log_ub4 hnR_pos).trans (by gcongr)
  have h3 : Real.log ((2 * k + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (2 * (k : ℝ) + 1) ^ (1 / 4 : ℝ) + 44 / 10 := by
    have h := log_ub4 (show (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) by positivity)
    push_cast at h ⊢; exact h
  have hmul : (Real.sqrt (n : ℝ) / 3 + 2) * Real.log (n : ℝ) ≤
      (Real.sqrt ((8 : ℝ) * (k : ℝ)) / 3 + 2) * ((1 / 2 : ℝ) * ((8 : ℝ) * (k : ℝ)) ^ (1 / 4 : ℝ) + 44 / 10) := by
    apply mul_le_mul (by linarith) h2 (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  linarith

private lemma large_k_region5 {k n : ℕ} (hk : 700 ≤ k) (hR4 : 8 * k < n) (hcube : n ^ 2 < k ^ 3)
    (hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k) : False := by
  have hkn : k ≤ n := by omega
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkn)
  have hkR_ge : (700 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hub := log_ub_choose (B := k) (by omega) hkn (fun p hp _ => hsmall p hp)
  have hlb5 : (69 / 100 : ℝ) * (k : ℝ) + (k : ℝ) * Real.log 4 ≤ Real.log (n.choose k : ℝ) := by
    have h1 := pow_le_pow_mul_choose n k hkn
    have h1R : (n : ℝ) ^ k ≤ (k : ℝ) ^ k * (n.choose k : ℝ) := by exact_mod_cast h1
    have hlog := Real.log_le_log (by positivity) h1R
    rw [Real.log_pow, Real.log_mul (by positivity) hch_pos.ne', Real.log_pow] at hlog
    have h8k : (8 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hR4.le
    have hlog_n : Real.log (8 * (k : ℝ)) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h8k
    rw [Real.log_mul (by norm_num) hkR_pos.ne', show (8 : ℝ) = 2 * 4 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)] at hlog_n
    have := log_two_ge_069
    nlinarith
  have hn_le_32 : (n : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by
    have hcubeR : (n : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by exact_mod_cast hcube.le
    have h := Real.rpow_le_rpow (by positivity) hcubeR (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hkR_pos.le] at h
    norm_num at h
    exact h
  have hsq_le : Real.sqrt (n : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((k : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hnR_pos.le hn_le_32 (by norm_num)
      _ = (k : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_mul hkR_pos.le]; norm_num
  have h8_le : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (k : ℝ) ^ (3 / 16 : ℝ) := by
    calc (n : ℝ) ^ (1 / 8 : ℝ) ≤ ((k : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow hnR_pos.le hn_le_32 (by norm_num)
      _ = (k : ℝ) ^ (3 / 16 : ℝ) := by rw [← Real.rpow_mul hkR_pos.le]; norm_num
  have hlog_n_le : Real.log (n : ℝ) ≤ 2 * (k : ℝ) ^ (3 / 16 : ℝ) + 32 / 10 := by
    linarith [log_ub8 hnR_pos, h8_le]
  have hprod_le : (Real.sqrt (n : ℝ) / 3 + 2) * Real.log (n : ℝ) ≤
      ((k : ℝ) ^ (3 / 4 : ℝ) / 3 + 2) * (2 * (k : ℝ) ^ (3 / 16 : ℝ) + 32 / 10) := by
    apply mul_le_mul (by linarith) hlog_n_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
  have h700_116 : (15 / 10 : ℝ) ≤ (700 : ℝ) ^ (1 / 16 : ℝ) := by
    have h1 : ((15 / 10 : ℝ) ^ 16) ^ (1 / 16 : ℝ) ≤ (700 : ℝ) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; linarith
  have h700_1316 : (200 : ℝ) ≤ (700 : ℝ) ^ (13 / 16 : ℝ) := by
    have h : (200 : ℝ) ^ 16 ≤ (700 : ℝ) ^ 13 := by norm_num
    have h1 : ((200 : ℝ) ^ 16) ^ (1 / 16 : ℝ) ≤ ((700 : ℝ) ^ 13) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1; exact h1
  have h700_14 := pow700_14
  have ht1516 : (k : ℝ) ^ (15 / 16 : ℝ) ≤ (k : ℝ) / (15 / 10 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]
    calc (k : ℝ) ^ (15 / 16 : ℝ) * (15 / 10 : ℝ)
        ≤ (k : ℝ) ^ (15 / 16 : ℝ) * (700 : ℝ) ^ (1 / 16 : ℝ) := by gcongr
      _ ≤ (k : ℝ) ^ (15 / 16 : ℝ) * (k : ℝ) ^ (1 / 16 : ℝ) := by
            gcongr
      _ = (k : ℝ) := by rw [← Real.rpow_add hkR_pos]; norm_num
  have ht34 : (k : ℝ) ^ (3 / 4 : ℝ) ≤ (k : ℝ) / (514 / 100 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]
    calc (k : ℝ) ^ (3 / 4 : ℝ) * (514 / 100 : ℝ)
        ≤ (k : ℝ) ^ (3 / 4 : ℝ) * (700 : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ ≤ (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) := by
            gcongr
      _ = (k : ℝ) := by rw [← Real.rpow_add hkR_pos]; norm_num
  have ht316 : (k : ℝ) ^ (3 / 16 : ℝ) ≤ (k : ℝ) / (200 : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]
    calc (k : ℝ) ^ (3 / 16 : ℝ) * (200 : ℝ)
        ≤ (k : ℝ) ^ (3 / 16 : ℝ) * (700 : ℝ) ^ (13 / 16 : ℝ) := by gcongr
      _ ≤ (k : ℝ) ^ (3 / 16 : ℝ) * (k : ℝ) ^ (13 / 16 : ℝ) := by
            gcongr
      _ = (k : ℝ) := by rw [← Real.rpow_add hkR_pos]; norm_num
  have hexp5 : ((k : ℝ) ^ (3 / 4 : ℝ) / 3 + 2) * (2 * (k : ℝ) ^ (3 / 16 : ℝ) + 32 / 10) =
      (2 / 3 : ℝ) * ((k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ)) +
      (32 / 30 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) + 4 * (k : ℝ) ^ (3 / 16 : ℝ) + 64 / 10 := by ring
  have hk1516 : (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ) = (k : ℝ) ^ (15 / 16 : ℝ) := by
    rw [← Real.rpow_add hkR_pos]; norm_num
  rw [hexp5, hk1516] at hprod_le
  linarith

private lemma sylvester_schur_large_k {k m : ℕ} (hk : 700 ≤ k) (hm : m ≥ k + 1) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  set n := m + k - 1
  by_cases hcube : k ^ 3 ≤ n ^ 2
  · exact sylvester_schur_of_cube_le_sq (by omega) hm hcube
  push Not at hcube
  by_contra hnone
  have hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k := by
    intro p hp
    by_contra hgt
    push Not at hgt
    exact hnone (exists_not_smooth_of_prime_dvd_choose (by omega) hm
      (Nat.prime_of_mem_primeFactors hp) hgt (Nat.dvd_of_mem_primeFactors hp))
  by_cases hR1 : 5 * n ≤ 12 * k
  · exact large_k_region1 hk (by omega) hR1 hsmall
  by_cases hR2 : 10 * n ≤ 31 * k
  · exact large_k_region2 hk (by omega) hR2 hsmall
  by_cases hR3 : n ≤ 5 * k
  · exact large_k_region3 hk (by omega) hR3 hsmall
  by_cases hR4 : n ≤ 8 * k
  · exact large_k_region4 hk (by omega) hR4 hsmall
  exact large_k_region5 hk (by omega) hcube hsmall

/-! ### Section 4: Small k (k ≤ 659) via exact prime chains and finite checks -/

private def isPrimeBoolAux (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeBoolAux n (d + 2) fuel'

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else isPrimeBoolAux n 3 n

private lemma isPrimeBoolAux_sound {n d fuel : ℕ} (hd_odd : d % 2 = 1) (hd_ge3 : 3 ≤ d)
    (hfuel : n ≤ d + 2 * fuel) (hndiv : ∀ q, 2 ≤ q → q < d → ¬ q ∣ n)
    (hres : isPrimeBoolAux n d fuel = true) :
    ∀ q, 2 ≤ q → q * q ≤ n → ¬ q ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro q hq2 hqsq
    have hq_lt : q < d := by nlinarith
    exact hndiv q hq2 hq_lt
  | succ fuel ih =>
    unfold isPrimeBoolAux at hres
    split_ifs at hres with hgt hmod
    · intro q hq2 hqsq
      have hq_lt : q < d := by nlinarith
      exact hndiv q hq2 hq_lt
    · exact ih (by omega) (by omega) (by omega) (fun q hq2 hqd => by
        by_cases h1 : q < d
        · exact hndiv q hq2 h1
        · by_cases h2 : q = d
          · subst h2; intro hdvd; exact hmod (by simp [Nat.mod_eq_zero_of_dvd hdvd])
          · have h3 : q = d + 1 := by omega
            subst h3
            intro hdvd
            have h2dvd : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
            exact hndiv 2 (by norm_num) (by omega) (h2dvd.trans hdvd)) hres

private lemma isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  split_ifs at h with hlt h2 heven
  · have : n = 2 := by simpa using h2
    subst this; exact Nat.prime_two
  · have hne2 : n ≠ 2 := by simpa using h2
    have hn_ge3 : 3 ≤ n := by omega
    have hnot2 : ¬ 2 ∣ n := fun hdvd => heven (by simp [Nat.mod_eq_zero_of_dvd hdvd])
    have hall := isPrimeBoolAux_sound (n := n) (d := 3) (fuel := n) (by norm_num) (by norm_num)
      (by omega) (fun q hq2 hq3 => by
        have hq_eq : q = 2 := by omega
        rw [hq_eq]; exact hnot2) h
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun q hq_lt hqd => ?_⟩
    by_contra hne1
    have hq_ge2 : 2 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hqd; omega
      · omega
    obtain ⟨r, hr⟩ := hqd
    have hr_ge2 : 2 ≤ r := by nlinarith
    by_cases hqr : q ≤ r
    · exact hall q hq_ge2 (by nlinarith) ⟨r, hr⟩
    · exact hall r hr_ge2 (by nlinarith) ⟨q, by linarith⟩


private def chainOk (step : ℕ) : List ℕ → Bool
  | [] => true
  | [p] => isPrimeBool p
  | p :: q :: rest => isPrimeBool p && decide (p < q ∧ q - p ≤ step) && chainOk step (q :: rest)

private lemma chainOk_exists_prime {step : ℕ} (hstep_pos : 0 < step) :
    ∀ l : List ℕ, chainOk step l = true →
      ∀ p0 plast m : ℕ, l.head? = some p0 → l.getLast? = some plast →
        p0 ≤ m → m ≤ plast → ∃ p : ℕ, p.Prime ∧ m ≤ p ∧ p < m + step := by
  intro l
  induction l with
  | nil => intro _ _ _ _ h; simp at h
  | cons a t ih =>
    cases t with
    | nil =>
      intro hok p0 plast m hhead hlast hge hle
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact ⟨a, isPrimeBool_sound hok, by omega, by omega⟩
    | cons b rest =>
      intro hok p0 plast m hhead hlast hge hle
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hp_a, hab_lt, hab_gap⟩, hok_tail⟩ := hok
      by_cases hmb : m ≤ b
      · by_cases hma : m = a
        · exact ⟨a, isPrimeBool_sound hp_a, by omega, by omega⟩
        · have hp_b : b.Prime := by
            cases rest with
            | nil => exact isPrimeBool_sound hok_tail
            | cons c rs =>
              simp only [chainOk, Bool.and_eq_true] at hok_tail
              exact isPrimeBool_sound hok_tail.1.1
          exact ⟨b, hp_b, hmb, by omega⟩
      · have hlast' : (b :: rest).getLast? = some plast := by
          simpa using hlast
        exact ih hok_tail b plast m rfl hlast' (by omega) hle

private def chain14 : List ℕ := [
  17, 31, 43, 53, 67, 79, 89, 103, 113, 127, 139, 151, 163, 173, 181,
  193, 199, 211, 223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 337,
  349, 359, 373, 383, 397, 409, 421, 433, 443, 457, 467, 479, 491, 503, 509
]
private def chain24 : List ℕ := [
  29, 53, 73, 97, 113, 137, 157, 181, 199, 223, 241, 263, 283, 307, 331,
  353, 373, 397, 421, 443, 467, 491, 509, 523, 547, 571, 593, 617, 641, 661,
  683, 701, 719, 743, 761, 773, 797, 821, 839, 863, 887, 911, 929, 953, 977,
  997, 1021, 1039, 1063, 1087, 1109, 1129, 1153, 1171, 1193
]
private def chain36 : List ℕ := [
  37, 73, 109, 139, 173, 199, 233, 269, 293, 317, 353, 389, 421, 457, 491,
  523, 557, 593, 619, 653, 683, 719, 751, 787, 823, 859, 887, 919, 953, 983,
  1019, 1051, 1087, 1123, 1153, 1187, 1223, 1259, 1291, 1327, 1361, 1381, 1409, 1439, 1471,
  1499, 1531, 1567, 1601, 1637, 1669, 1699, 1733, 1759, 1789, 1823, 1847, 1879, 1913, 1949,
  1979, 2011
]
private def chain46a : List ℕ := [
  47, 89, 131, 173, 211, 257, 293, 337, 383, 421, 467, 509, 547, 593, 631,
  677, 719, 761, 797, 839, 883, 929, 971, 1013, 1051, 1097, 1129, 1171, 1217, 1259,
  1303, 1327, 1373, 1409, 1453, 1499, 1543, 1583, 1627, 1669, 1709, 1753, 1789, 1831, 1877,
  1913, 1951, 1997, 2039, 2083, 2129, 2161, 2207, 2251, 2297, 2341, 2383, 2423, 2467, 2503,
  2549, 2593, 2633, 2677, 2719, 2753, 2797, 2843, 2887, 2927, 2971, 3011, 3049, 3089, 3121,
  3167, 3209, 3253, 3299, 3343, 3389, 3433, 3469, 3511, 3557, 3593, 3637, 3677, 3719, 3761,
  3803, 3847, 3889, 3931, 3967, 4013, 4057, 4099, 4139, 4177, 4219, 4261, 4297, 4339, 4373,
  4409, 4451, 4493, 4523, 4567, 4603, 4649, 4691, 4733, 4759
]
private def chain46b : List ℕ := [
  4759, 4801, 4831, 4877, 4919, 4957, 5003, 5039, 5081, 5119, 5153, 5197, 5237, 5281, 5323,
  5351, 5393, 5437, 5483, 5527, 5573, 5591, 5623, 5669, 5711, 5749, 5791, 5827, 5869, 5903,
  5939, 5981, 6011, 6053, 6091, 6133, 6173, 6217, 6263, 6301, 6343, 6389, 6427, 6473, 6491,
  6529, 6571, 6607, 6653, 6691, 6737, 6781, 6827, 6871, 6917, 6961, 7001, 7043, 7079, 7121,
  7159, 7193, 7237, 7283, 7321, 7351, 7393, 7433, 7477, 7523, 7561, 7607, 7649, 7691, 7727,
  7759, 7793, 7829, 7873, 7919, 7963, 8009, 8053, 8093, 8123, 8167, 8209, 8243, 8287, 8329,
  8369, 8389, 8431, 8467, 8513, 8543, 8581, 8627, 8669, 8713, 8753, 8783, 8821, 8867, 8893,
  8933, 8971, 9013, 9059, 9103, 9137, 9181, 9227, 9257, 9293, 9337
]
private def chain46c1 : List ℕ := [
  9337, 9377, 9421, 9467, 9511, 9551, 9587, 9631, 9677, 9721, 9767, 9811, 9857, 9901, 9941,
  9973, 10009, 10039, 10079, 10111, 10151, 10193, 10223, 10267, 10313, 10357, 10399, 10433, 10477, 10513,
  10559, 10601, 10639, 10667, 10711, 10753, 10799, 10837, 10883, 10909, 10949, 10993, 11027, 11071, 11117,
  11161, 11197, 11243, 11287, 11329, 11369, 11411, 11447, 11491, 11527, 11551, 11597, 11633, 11677, 11719
]
private def chain46c2 : List ℕ := [
  11719, 11743, 11789, 11833, 11867, 11909, 11953, 11987, 12011, 12049, 12073, 12119, 12163, 12203, 12241, 12281,
  12323, 12347, 12391, 12437, 12479, 12517, 12553, 12589, 12619, 12659, 12703, 12743, 12781, 12823, 12853,
  12899, 12941, 12983, 13009, 13049, 13093, 13127, 13171, 13217, 13259, 13297, 13339, 13381, 13421, 13463,
  13499, 13537, 13577, 13619, 13649, 13693, 13729, 13763, 13807, 13841, 13883
]
private def chain46d1 : List ℕ := [
  13883, 13921, 13967, 14011, 14057, 14087, 14107, 14153, 14197, 14243, 14281, 14327, 14369, 14411, 14449,
  14489, 14533, 14563, 14593, 14639, 14683, 14723, 14767, 14813, 14851, 14897, 14939, 14983, 15017, 15061,
  15107, 15149, 15193, 15233, 15277, 15319, 15361, 15401, 15443, 15473, 15511, 15551, 15583, 15629, 15671,
  15683, 15727, 15773, 15817, 15859, 15901, 15937, 15973, 16007, 16033, 16073, 16111, 16141, 16187, 16231
]
private def chain46d2 : List ℕ := [
  16231, 16273, 16319, 16363, 16381, 16427, 16453, 16493, 16529, 16573, 16619, 16661, 16703, 16747, 16787, 16831,
  16871, 16903, 16943, 16987, 17033, 17077, 17123, 17167, 17209, 17239, 17257, 17299, 17341, 17387, 17431,
  17477, 17519, 17551, 17597, 17627, 17669, 17713, 17749, 17791, 17837, 17881, 17923, 17959, 17989, 18013,
  18059, 18097, 18143, 18181, 18223, 18269, 18313, 18353, 18397, 18443, 18481
]

private lemma chain14_ok : chainOk 14 chain14 = true := by decide
private lemma chain24_ok : chainOk 24 chain24 = true := by decide
private lemma chain36_ok : chainOk 36 chain36 = true := by decide
private lemma chain46a_ok : chainOk 46 chain46a = true := by decide
private lemma chain46b_ok : chainOk 46 chain46b = true := by decide
private lemma chain46c1_ok : chainOk 46 chain46c1 = true := by decide
private lemma chain46c2_ok : chainOk 46 chain46c2 = true := by decide
private lemma chain46d1_ok : chainOk 46 chain46d1 = true := by decide
private lemma chain46d2_ok : chainOk 46 chain46d2 = true := by decide

private lemma sylvester_schur_of_chain {step k m p0 plast : ℕ} {l : List ℕ}
    (hstep_pos : 0 < step) (hstep : step ≤ k) (hm : m ≥ k + 1) (hok : chainOk step l = true)
    (hhead : l.head? = some p0) (hlast : l.getLast? = some plast)
    (hp0_le : p0 < 2 * k + 1) (hm_le : m ≤ plast) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  by_cases hm_lt : m < p0
  · have hp0_prime : p0.Prime := by
      cases l with
      | nil => simp at hhead
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        cases t with
        | nil => exact isPrimeBool_sound hok
        | cons b rest =>
          simp only [chainOk, Bool.and_eq_true] at hok
          exact isPrimeBool_sound hok.1.1
    exact exists_not_smooth_of_prime_in_Ico hm hp0_prime (by omega) (by omega)
  · obtain ⟨p, hp, hmp, hpk⟩ := chainOk_exists_prime hstep_pos l hok p0 plast m hhead hlast (by omega) hm_le
    exact exists_not_smooth_of_prime_in_Ico hm hp hmp (by omega)

private def hasPrimeFactorGt (i k : ℕ) : Bool :=
  (List.range (i + 1)).any (fun p => decide (k < p) && decide (i % p == 0) && isPrimeBool p)

private lemma hasPrimeFactorGt_sound {i k : ℕ} (h : hasPrimeFactorGt i k = true) :
    ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  unfold hasPrimeFactorGt at h
  rw [List.any_eq_true] at h
  obtain ⟨p, _, hp⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨hkp, hmod⟩, hpr⟩ := hp
  rw [Nat.mem_smoothNumbers]
  push Not
  intro hi0
  exact ⟨p, (Nat.mem_primeFactorsList hi0).2 ⟨isPrimeBool_sound hpr, Nat.dvd_of_mod_eq_zero hmod⟩, by omega⟩

private def checkRange (k mMin mMax : ℕ) : Bool :=
  (List.range (mMax + 1 - mMin)).all (fun d =>
    let m := mMin + d
    (List.range k).any (fun j => hasPrimeFactorGt (m + j) k))

private lemma checkRange_sound {k mMin mMax m : ℕ} (hm1 : mMin ≤ m) (hm2 : m ≤ mMax)
    (h : checkRange k mMin mMax = true) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  unfold checkRange at h
  rw [List.all_eq_true] at h
  have hd : m - mMin ∈ List.range (mMax + 1 - mMin) := List.mem_range.2 (by omega)
  have h1 := h (m - mMin) hd
  rw [List.any_eq_true] at h1
  obtain ⟨j, hj, h2⟩ := h1
  rw [List.mem_range] at hj
  have heq : mMin + (m - mMin) + j = m + j := by omega
  rw [heq] at h2
  refine ⟨m + j, ⟨by omega, by omega⟩, hasPrimeFactorGt_sound h2⟩

private lemma small_k_check_3 : checkRange 3 4 10 = true := by decide
private lemma small_k_check_4 : checkRange 4 5 10 = true := by decide
private lemma small_k_check_5 : checkRange 5 6 16 = true := by decide
private lemma small_k_check_6 : checkRange 6 7 14 = true := by decide
private lemma small_k_check_7 : checkRange 7 8 25 = true := by decide
private lemma small_k_check_8 : checkRange 8 9 65 = true := by decide
private lemma small_k_check_9 : checkRange 9 10 81 = true := by decide
private lemma small_k_check_10 : checkRange 10 11 100 = true := by decide
private lemma small_k_check_11a : checkRange 11 12 66 = true := by decide
private lemma small_k_check_11b : checkRange 11 67 121 = true := by decide
private lemma small_k_check_12a : checkRange 12 13 78 = true := by decide
private lemma small_k_check_12b : checkRange 12 79 144 = true := by decide
private lemma small_k_check_13a : checkRange 13 14 91 = true := by decide
private lemma small_k_check_13b : checkRange 13 92 130 = true := by decide
private lemma small_k_check_13c : checkRange 13 131 169 = true := by decide

private lemma sylvester_schur_small_k_large_n {k m : ℕ} (hk3 : 3 ≤ k) (hk8 : k ≤ 8) (hm : m ≥ k + 1)
    (hbig : (k = 3 → 9 ≤ m + k - 1) ∧ (k = 4 → 9 ≤ m + k - 1) ∧
            (k = 5 → 16 ≤ m + k - 1) ∧ (k = 6 → 14 ≤ m + k - 1) ∧
            (k = 7 → 25 ≤ m + k - 1) ∧ (k = 8 → 65 ≤ m + k - 1)) :
    ∃ i ∈ Set.Ico m (m + k), ¬ i ∈ Nat.smoothNumbers (k + 1) := by
  set n := m + k - 1
  have hn_pos : 0 < n := by omega
  have hkn : k ≤ n := by omega
  by_contra hnone
  have hsmall : ∀ p ∈ (n.choose k).primeFactors, p ≤ k := by
    intro p hp
    by_contra hgt
    push Not at hgt
    exact hnone (exists_not_smooth_of_prime_dvd_choose (by omega) hm
      (Nat.prime_of_mem_primeFactors hp) hgt (Nat.dvd_of_mem_primeFactors hp))
  have hub := choose_le_pow_pCount hn_pos hkn hsmall
  interval_cases k
  · -- k = 3, pCount 3 = 2, n >= 9
    have hpc : pCount 3 = 2 := by decide
    have hn9 : 9 ≤ n := hbig.1 rfl
    have hlb := pow_le_pow_mul_choose n 3 hkn
    by_cases hn28 : 28 ≤ n
    · have h1 : n ^ 3 ≤ 3 ^ 3 * n ^ 2 := hlb.trans (Nat.mul_le_mul_left _ (by rw [hpc] at hub; exact hub))
      have h2 : n ^ 2 * n ≤ n ^ 2 * 27 := by
        calc n ^ 2 * n = n ^ 3 := by ring
          _ ≤ 3 ^ 3 * n ^ 2 := h1
          _ = n ^ 2 * 27 := by ring
      have := Nat.le_of_mul_le_mul_left h2 (by positivity)
      omega
    · have hchk : ∀ t ∈ Finset.Icc 9 27, t ^ 2 < t.choose 3 := by decide
      have := hchk n (Finset.mem_Icc.2 ⟨hn9, by omega⟩)
      rw [hpc] at hub; omega
  · -- k = 4, pCount 4 = 2, n >= 9
    have hpc : pCount 4 = 2 := by decide
    have hn9 : 9 ≤ n := hbig.2.1 rfl
    have hlb := pow_le_pow_mul_choose n 4 hkn
    by_cases hn17 : 17 ≤ n
    · have h1 : n ^ 4 ≤ 4 ^ 4 * n ^ 2 := hlb.trans (Nat.mul_le_mul_left _ (by rw [hpc] at hub; exact hub))
      have h2 : n ^ 2 * n ^ 2 ≤ n ^ 2 * 256 := by
        calc n ^ 2 * n ^ 2 = n ^ 4 := by ring
          _ ≤ 4 ^ 4 * n ^ 2 := h1
          _ = n ^ 2 * 256 := by ring
      have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
      have : 17 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn17 2
      omega
    · have hchk : ∀ t ∈ Finset.Icc 9 16, t ^ 2 < t.choose 4 := by decide
      have := hchk n (Finset.mem_Icc.2 ⟨hn9, by omega⟩)
      rw [hpc] at hub; omega
  · -- k = 5, pCount 5 = 3, n >= 16
    have hpc : pCount 5 = 3 := by decide
    have hn16 : 16 ≤ n := hbig.2.2.1 rfl
    have hlb := pow_le_pow_mul_choose n 5 hkn
    by_cases hn56 : 56 ≤ n
    · have h1 : n ^ 5 ≤ 5 ^ 5 * n ^ 3 := hlb.trans (Nat.mul_le_mul_left _ (by rw [hpc] at hub; exact hub))
      have h2 : n ^ 3 * n ^ 2 ≤ n ^ 3 * 3125 := by
        calc n ^ 3 * n ^ 2 = n ^ 5 := by ring
          _ ≤ 5 ^ 5 * n ^ 3 := h1
          _ = n ^ 3 * 3125 := by ring
      have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
      have : 56 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn56 2
      omega
    · have hchk : ∀ t ∈ Finset.Icc 16 55, t ^ 3 < t.choose 5 := by decide
      have := hchk n (Finset.mem_Icc.2 ⟨hn16, by omega⟩)
      rw [hpc] at hub; omega
  · -- k = 6, pCount 6 = 3, n >= 14
    have hpc : pCount 6 = 3 := by decide
    have hn14 : 14 ≤ n := hbig.2.2.2.1 rfl
    have hlb := pow_le_pow_mul_choose n 6 hkn
    by_cases hn37 : 37 ≤ n
    · have h1 : n ^ 6 ≤ 6 ^ 6 * n ^ 3 := hlb.trans (Nat.mul_le_mul_left _ (by rw [hpc] at hub; exact hub))
      have h2 : n ^ 3 * n ^ 3 ≤ n ^ 3 * 6 ^ 6 := by
        calc n ^ 3 * n ^ 3 = n ^ 6 := by ring
          _ ≤ 6 ^ 6 * n ^ 3 := h1
          _ = n ^ 3 * 6 ^ 6 := by ring
      have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
      have : 37 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn37 3
      omega
    · have hchk : ∀ t ∈ Finset.Icc 14 36, t ^ 3 < t.choose 6 := by decide
      have := hchk n (Finset.mem_Icc.2 ⟨hn14, by omega⟩)
      rw [hpc] at hub; omega
  · -- k = 7, pCount 7 = 4, n >= 25
    have hpc : pCount 7 = 4 := by decide
    have hn25 : 25 ≤ n := hbig.2.2.2.2.1 rfl
    have hlb := pow_le_pow_mul_choose n 7 hkn
    by_cases hn94 : 94 ≤ n
    · have h1 : n ^ 7 ≤ 7 ^ 7 * n ^ 4 := hlb.trans (Nat.mul_le_mul_left _ (by rw [hpc] at hub; exact hub))
      have h2 : n ^ 4 * n ^ 3 ≤ n ^ 4 * 7 ^ 7 := by
        calc n ^ 4 * n ^ 3 = n ^ 7 := by ring
          _ ≤ 7 ^ 7 * n ^ 4 := h1
          _ = n ^ 4 * 7 ^ 7 := by ring
      have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
      have : 94 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn94 3
      omega
    · have hchk : ∀ t ∈ Finset.Icc 25 93, t ^ 4 < t.choose 7 := by decide
      have := hchk n (Finset.mem_Icc.2 ⟨hn25, by omega⟩)
      rw [hpc] at hub; omega
  · -- k = 8, pCount 8 = 4, n >= 65
    have hpc : pCount 8 = 4 := by decide
    have hn65 : 65 ≤ n := hbig.2.2.2.2.2 rfl
    have hlb := pow_le_pow_mul_choose n 8 hkn
    have h1 : n ^ 8 ≤ 8 ^ 8 * n ^ 4 := hlb.trans (Nat.mul_le_mul_left _ (by rw [hpc] at hub; exact hub))
    have h2 : n ^ 4 * n ^ 4 ≤ n ^ 4 * 8 ^ 8 := by
      calc n ^ 4 * n ^ 4 = n ^ 8 := by ring
        _ ≤ 8 ^ 8 * n ^ 4 := h1
        _ = n ^ 4 * 8 ^ 8 := by ring
    have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
    have : 65 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hn65 4
    omega

end Proof

/-! ### Section 5: Main Theorem -/

theorem erdos_961.sylvester_schur (k : ℕ) (hk : 0 < k) : Erdos961Prop k k := by
  intro m hm
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨m, ⟨le_refl m, by omega⟩, ?_⟩
    rw [Nat.mem_smoothNumbers]
    push Not
    intro hm0
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, (Nat.mem_primeFactorsList hm0).2 ⟨hp, hpm⟩, hp.two_le⟩
  by_cases hk2 : k = 2
  · subst hk2
    by_cases hodd : m % 2 = 1
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have hp_ge3 : 3 ≤ p := by
        have := hp.two_le
        have hne2 : p ≠ 2 := fun h => by subst h; omega
        omega
      refine ⟨m, ⟨le_refl m, by omega⟩, ?_⟩
      rw [Nat.mem_smoothNumbers]; push Not; intro hm0
      exact ⟨p, (Nat.mem_primeFactorsList hm0).2 ⟨hp, hpm⟩, by omega⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m + 1 ≠ 1)
      have hp_ge3 : 3 ≤ p := by
        have := hp.two_le
        have hne2 : p ≠ 2 := fun h => by subst h; omega
        omega
      refine ⟨m + 1, ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mem_smoothNumbers]; push Not; intro hm0
      exact ⟨p, (Nat.mem_primeFactorsList hm0).2 ⟨hp, hpm⟩, by omega⟩
  by_cases hk8 : k ≤ 8
  · by_cases hsmall_m : (k = 3 ∧ m ≤ 10) ∨ (k = 4 ∧ m ≤ 10) ∨ (k = 5 ∧ m ≤ 16) ∨
        (k = 6 ∧ m ≤ 14) ∨ (k = 7 ∧ m ≤ 25) ∨ (k = 8 ∧ m ≤ 65)
    · rcases hsmall_m with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact checkRange_sound (by omega) h small_k_check_3
      · exact checkRange_sound (by omega) h small_k_check_4
      · exact checkRange_sound (by omega) h small_k_check_5
      · exact checkRange_sound (by omega) h small_k_check_6
      · exact checkRange_sound (by omega) h small_k_check_7
      · exact checkRange_sound (by omega) h small_k_check_8
    · exact sylvester_schur_small_k_large_n (by omega) hk8 hm
        ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  by_cases hk13 : k ≤ 13
  · by_cases hsq : k ^ 2 ≤ m + k - 1
    · exact sylvester_schur_of_sq_le (by omega) hm hsq
    · interval_cases k
      · exact checkRange_sound (by omega) (by omega) small_k_check_9
      · exact checkRange_sound (by omega) (by omega) small_k_check_10
      · by_cases hm66 : m ≤ 66
        · exact checkRange_sound (by omega) hm66 small_k_check_11a
        · exact checkRange_sound (by omega) (by omega) small_k_check_11b
      · by_cases hm78 : m ≤ 78
        · exact checkRange_sound (by omega) hm78 small_k_check_12a
        · exact checkRange_sound (by omega) (by omega) small_k_check_12b
      · by_cases hm91 : m ≤ 91
        · exact checkRange_sound (by omega) hm91 small_k_check_13a
        · by_cases hm130 : m ≤ 130
          · exact checkRange_sound (by omega) hm130 small_k_check_13b
          · exact checkRange_sound (by omega) (by omega) small_k_check_13c
  by_cases hk23 : k ≤ 23
  · by_cases hsq : k ^ 2 ≤ m + k - 1
    · exact sylvester_schur_of_sq_le (by omega) hm hsq
    · have hm_le : m ≤ 509 := by
        have h1 : m + k ≤ k * k := by rw [← sq]; omega
        nlinarith
      exact sylvester_schur_of_chain (step := 14) (l := chain14) (p0 := 17) (plast := 509)
        (by norm_num) (by omega) hm chain14_ok rfl rfl (by omega) hm_le
  by_cases hk35 : k ≤ 35
  · by_cases hsq : k ^ 2 ≤ m + k - 1
    · exact sylvester_schur_of_sq_le (by omega) hm hsq
    · have hm_le : m ≤ 1193 := by
        have h1 : m + k ≤ k * k := by rw [← sq]; omega
        nlinarith
      exact sylvester_schur_of_chain (step := 24) (l := chain24) (p0 := 29) (plast := 1193)
        (by norm_num) (by omega) hm chain24_ok rfl rfl (by omega) hm_le
  by_cases hk45 : k ≤ 45
  · by_cases hsq : k ^ 2 ≤ m + k - 1
    · exact sylvester_schur_of_sq_le (by omega) hm hsq
    · have hm_le : m ≤ 2011 := by
        have h1 : m + k ≤ k * k := by rw [← sq]; omega
        nlinarith
      exact sylvester_schur_of_chain (step := 36) (l := chain36) (p0 := 37) (plast := 2011)
        (by norm_num) (by omega) hm chain36_ok rfl rfl (by omega) hm_le
  by_cases hk699 : k ≤ 699
  · by_cases hcube : k ^ 3 ≤ (m + k - 1) ^ 2
    · exact sylvester_schur_of_cube_le_sq (by omega) hm hcube
    · have hm_le : m ≤ 18481 := by
        have h1 : (m + k - 1) ^ 2 < 699 ^ 3 := by
          have : k ^ 3 ≤ 699 ^ 3 := Nat.pow_le_pow_left hk699 3
          omega
        have h2 : m + k - 1 < 18481 := by nlinarith
        omega
      by_cases hm_a : m ≤ 4759
      · exact sylvester_schur_of_chain (step := 46) (l := chain46a) (p0 := 47) (plast := 4759)
          (by norm_num) (by omega) hm chain46a_ok rfl rfl (by omega) hm_a
      · by_cases hm_b : m ≤ 9337
        · obtain ⟨p, hp, hmp, hpk⟩ := chainOk_exists_prime (step := 46) (by norm_num) chain46b chain46b_ok
            4759 9337 m rfl rfl (by omega) hm_b
          exact exists_not_smooth_of_prime_in_Ico hm hp hmp (by omega)
        · by_cases hm_c1 : m ≤ 11719
          · obtain ⟨p, hp, hmp, hpk⟩ := chainOk_exists_prime (step := 46) (by norm_num) chain46c1 chain46c1_ok
              9337 11719 m rfl rfl (by omega) hm_c1
            exact exists_not_smooth_of_prime_in_Ico hm hp hmp (by omega)
          · by_cases hm_c2 : m ≤ 13883
            · obtain ⟨p, hp, hmp, hpk⟩ := chainOk_exists_prime (step := 46) (by norm_num) chain46c2 chain46c2_ok
                11719 13883 m rfl rfl (by omega) hm_c2
              exact exists_not_smooth_of_prime_in_Ico hm hp hmp (by omega)
            · by_cases hm_d1 : m ≤ 16231
              · obtain ⟨p, hp, hmp, hpk⟩ := chainOk_exists_prime (step := 46) (by norm_num) chain46d1 chain46d1_ok
                  13883 16231 m rfl rfl (by omega) hm_d1
                exact exists_not_smooth_of_prime_in_Ico hm hp hmp (by omega)
              · obtain ⟨p, hp, hmp, hpk⟩ := chainOk_exists_prime (step := 46) (by norm_num) chain46d2 chain46d2_ok
                  16231 18481 m rfl rfl (by omega) hm_le
                exact exists_not_smooth_of_prime_in_Ico hm hp hmp (by omega)
  · exact sylvester_schur_large_k (by omega) hm

end Erdos961
