/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Compactness.Compact

/-!
# Classical Real-Rootedness, Rolle, Hurwitz, Pólya–Schur, and Descartes Tools

Self-contained proofs of real-rootedness basics, Rolle's theorem for polynomials, Hurwitz
closedness (via projective `S^1` compactness, allowing degree drop) and multiple-root limits
(via monic quadratic division), perturbation instability, Pólya–Schur diagonal sign condition,
and the one-sign-change Descartes bound.
-/

public section

namespace BLS082

open Polynomial Filter Topology

/-! ### Section 1: Basic Real-Rootedness & Complex Root Characterization -/

lemma isRealRooted_zero : IsRealRooted 0 := Polynomial.Splits.zero

lemma isRealRooted_C (a : ℝ) : IsRealRooted (C a) := Polynomial.Splits.C a

lemma isRealRooted_X_sub_C (a : ℝ) : IsRealRooted (X - C a) := Polynomial.Splits.X_sub_C a

lemma isRealRooted_X_add_C (a : ℝ) : IsRealRooted (X + C a) := by
  simpa [sub_neg_eq_add] using isRealRooted_X_sub_C (-a)

lemma isRealRooted_X : IsRealRooted (X : Polynomial ℝ) := Polynomial.Splits.X

lemma isRealRooted_C_mul_X_sub_C (a b : ℝ) : IsRealRooted (C a * X - C b) := by
  by_cases ha : a = 0
  · subst ha; simpa using isRealRooted_C (-b)
  · have h : C a * X - C b = C a * (X - C (b / a)) := by
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ ha]
    rw [h]
    exact (isRealRooted_C a).mul (isRealRooted_X_sub_C (b / a))

lemma isRealRooted_mul {p q : Polynomial ℝ} (hp : IsRealRooted p) (hq : IsRealRooted q) :
    IsRealRooted (p * q) :=
  hp.mul hq

lemma isRealRooted_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, IsRealRooted (f i)) : IsRealRooted (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRealRooted_C 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isRealRooted_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isRealRooted_pow {p : Polynomial ℝ} (hp : IsRealRooted p) (n : ℕ) :
    IsRealRooted (p ^ n) := by
  induction n with
  | zero => simpa using isRealRooted_C 1
  | succ n ih => rw [pow_succ]; exact isRealRooted_mul ih hp

lemma isRealRooted_of_dvd {p q : Polynomial ℝ} (hp : p ≠ 0) (hdvd : q ∣ p)
    (h : IsRealRooted p) : IsRealRooted q :=
  h.of_dvd hp hdvd

lemma isRealRooted_iff_card_roots {p : Polynomial ℝ} :
    IsRealRooted p ↔ p.roots.card = p.natDegree :=
  Polynomial.splits_iff_card_roots

lemma isRealRooted_eq_C_mul_prod_roots {p : Polynomial ℝ} (hp : IsRealRooted p) :
    p = C p.leadingCoeff * (p.roots.map (fun r => X - C r)).prod :=
  Polynomial.Splits.eq_prod_roots hp

lemma isRealRooted_of_natDegree_le_one {p : Polynomial ℝ} (hp : p.natDegree ≤ 1) :
    IsRealRooted p := by
  have h : p = C (p.coeff 1) * X - C (-(p.coeff 0)) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]
  rw [h]
  exact isRealRooted_C_mul_X_sub_C _ _

lemma isRealRooted_iff_complex_roots_real {p : Polynomial ℝ} (hp : p ≠ 0) :
    IsRealRooted p ↔ ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0 := by
  constructor
  · intro h z hz
    have heq := isRealRooted_eq_C_mul_prod_roots h
    rw [heq] at hz
    simp only [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
      map_sub, aeval_X, mul_eq_zero, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hz
    rcases hz with hlc | ⟨r, _, hr⟩
    · exfalso
      exact (leadingCoeff_ne_zero.mpr hp) (Complex.ofReal_eq_zero.mp hlc)
    · have : z = (r : ℂ) := sub_eq_zero.mp hr
      rw [this, Complex.ofReal_im]
  · intro hall
    -- Strong induction on p.natDegree
    suffices ∀ n (q : Polynomial ℝ), q ≠ 0 → q.natDegree = n →
        (∀ z : ℂ, Polynomial.aeval z q = 0 → z.im = 0) → IsRealRooted q by
      exact this p.natDegree p hp rfl hall
    intro n
    induction n with
    | zero =>
      intro q _ hdeg _
      exact isRealRooted_of_natDegree_le_one (by omega)
    | succ n ih =>
      intro q hqne hdeg hqall
      have hqmap_deg : 0 < (q.map (algebraMap ℝ ℂ)).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hdeg]; omega
      have hqmap_ne : q.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hqne
      have hqmap_deg_ne : (q.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hqmap_ne]
        exact_mod_cast (ne_of_gt hqmap_deg)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap ℝ ℂ)) hqmap_deg_ne
      have hqz : Polynomial.aeval z q = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hz
      have hzim : z.im = 0 := hqall z hqz
      have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzim])
      have hqre : q.eval z.re = 0 := by
        rw [hzreal] at hqz
        have h1 : Polynomial.aeval (z.re : ℂ) q = ((q.eval z.re : ℝ) : ℂ) := by
          simpa using (Polynomial.aeval_algebraMap_apply ℂ z.re q)
        rw [h1] at hqz
        exact Complex.ofReal_eq_zero.mp hqz
      rcases Polynomial.dvd_iff_isRoot.mpr hqre with ⟨r, hr⟩
      have hrne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hqne hr
      have hXne : (X - C z.re : Polynomial ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero z.re
      have hrdeg : r.natDegree = n := by
        have hmul := Polynomial.natDegree_mul hXne hrne
        rw [← hr, hdeg, Polynomial.natDegree_X_sub_C] at hmul
        omega
      have hrall : ∀ w : ℂ, Polynomial.aeval w r = 0 → w.im = 0 := fun w hw =>
        hqall w (by rw [hr, map_mul, hw, mul_zero])
      rw [hr]
      exact isRealRooted_mul (isRealRooted_X_sub_C z.re) (ih r hrne hrdeg hrall)

lemma isRealRooted_comp_linear {p : Polynomial ℝ} {a b : ℝ} (ha : a ≠ 0) :
    IsRealRooted (p.comp (C a * X + C b)) ↔ IsRealRooted p := by
  by_cases hp : p = 0
  · subst hp; simp [isRealRooted_zero]
  have hcomp_ne : p.comp (C a * X + C b) ≠ 0 := by
    intro h0
    have hinv : (p.comp (C a * X + C b)).comp (C a⁻¹ * X - C (b / a)) = p := by
      rw [Polynomial.comp_assoc]
      have hlin : (C a * X + C b).comp (C a⁻¹ * X - C (b / a)) = X := by
        rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
          Polynomial.X_comp, mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one,
          one_mul, ← map_mul, mul_div_cancel₀ _ ha, sub_add_cancel]
      rw [hlin, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hinv
    exact hp hinv.symm
  rw [isRealRooted_iff_complex_roots_real hcomp_ne, isRealRooted_iff_complex_roots_real hp]
  constructor
  · intro h z hz
    have hval : Polynomial.aeval ((z - (b : ℂ)) / (a : ℂ)) (p.comp (C a * X + C b)) = 0 := by
      rw [Polynomial.aeval_comp]
      have hlin : Polynomial.aeval ((z - (b : ℂ)) / (a : ℂ)) (C a * X + C b) = z := by
        simp only [map_add, map_mul, aeval_C, aeval_X]
        change (a : ℂ) * ((z - (b : ℂ)) / (a : ℂ)) + (b : ℂ) = z
        have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
        field_simp [ha']
        ring
      rw [hlin, hz]
    have him := h ((z - (b : ℂ)) / (a : ℂ)) hval
    have hre : ((z - (b : ℂ)) / (a : ℂ)).im = z.im / a := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_im, mul_zero,
        zero_add, sub_zero, div_eq_mul_inv]
    rw [hre, div_eq_zero_iff] at him
    exact him.resolve_right ha
  · intro h z hz
    rw [Polynomial.aeval_comp] at hz
    have him := h _ hz
    have hval : (Polynomial.aeval z (C a * X + C b)).im = a * z.im := by
      simp only [map_add, map_mul, aeval_C, aeval_X]
      change ((a : ℂ) * z + (b : ℂ)).im = a * z.im
      simp [Complex.mul_im]
    rw [hval, mul_eq_zero] at him
    exact him.resolve_left ha

lemma coeffRev_coeff (m : ℕ) (f : Polynomial ℝ) (k : ℕ) :
    (coeffRev m f).coeff k = if k ≤ m then f.coeff (m - k) else 0 := by
  unfold coeffRev
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm, Finset.sum_eq_single k]
    · simp
    · intro b _ hb; exact ite_eq_right (Ne.symm hb)
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · rw [ite_eq_right hkm]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    exact ite_eq_right (by omega)

lemma coeffRev_natDegree_le (m : ℕ) (f : Polynomial ℝ) : (coeffRev m f).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  rw [coeffRev_coeff, ite_eq_right (not_le.mpr hk)]

lemma coeffRev_eval {m : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ m) {u : ℝ} (hu : u ≠ 0) :
    (coeffRev m f).eval u = u ^ m * f.eval (1 / u) := by
  unfold coeffRev
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k => u ^ m * (f.coeff k * (1 / u) ^ k)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m + 1 - 1 - k = m - k := by omega
  rw [hsub]
  have hpow : u ^ m * (1 / u) ^ (m - k) = u ^ k := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hu]
    have : (m : ℤ) - ((m - k : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [this, zpow_natCast]
  calc
    f.coeff (m - k) * u ^ k = f.coeff (m - k) * (u ^ m * (1 / u) ^ (m - k)) := by rw [hpow]
    _ = u ^ m * (f.coeff (m - k) * (1 / u) ^ (m - k)) := by ring

lemma coeffRev_aeval_complex {m : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ m) {z : ℂ}
    (hz : z ≠ 0) :
    Polynomial.aeval z (coeffRev m f) = z ^ m * Polynomial.aeval (1 / z) f := by
  unfold coeffRev
  rw [map_sum]
  simp only [map_mul, aeval_C, map_pow, aeval_X]
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  simp only [Algebra.smul_def]
  rw [← Finset.sum_range_reflect (fun k => z ^ m * ((algebraMap ℝ ℂ (f.coeff k)) * (1 / z) ^ k)) (m + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m + 1 - 1 - k = m - k := by omega
  rw [hsub]
  have hpow : z ^ m * (1 / z) ^ (m - k) = z ^ k := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hz]
    have : (m : ℤ) - ((m - k : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [this, zpow_natCast]
  calc
    algebraMap ℝ ℂ (f.coeff (m - k)) * z ^ k
        = algebraMap ℝ ℂ (f.coeff (m - k)) * (z ^ m * (1 / z) ^ (m - k)) := by rw [hpow]
    _ = z ^ m * (algebraMap ℝ ℂ (f.coeff (m - k)) * (1 / z) ^ (m - k)) := by ring

lemma coeffRev_eq_zero_iff {m : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ m) :
    coeffRev m f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext k
    by_cases hk : k ≤ m
    · have := congrArg (fun p => p.coeff (m - k)) h
      rw [coeffRev_coeff, ite_eq_left (Nat.sub_le m k), Nat.sub_sub_self hk] at this
      simpa using this
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp hk))
  · rintro rfl
    ext k
    simp [coeffRev_coeff]

lemma isRealRooted_coeffRev {m : ℕ} {f : Polynomial ℝ} (hdeg : f.natDegree ≤ m) :
    IsRealRooted (coeffRev m f) ↔ IsRealRooted f := by
  by_cases hf : f = 0
  · subst hf
    have : coeffRev m 0 = 0 := (coeffRev_eq_zero_iff hdeg).mpr rfl
    rw [this]
  have hrev_ne : coeffRev m f ≠ 0 := mt (coeffRev_eq_zero_iff hdeg).mp hf
  rw [isRealRooted_iff_complex_roots_real hrev_ne, isRealRooted_iff_complex_roots_real hf]
  constructor
  · intro h z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    have hinv : Polynomial.aeval (1 / z) (coeffRev m f) = 0 := by
      rw [coeffRev_aeval_complex hdeg (one_div_ne_zero hz0), one_div_one_div, hz, mul_zero]
    have him := h (1 / z) hinv
    rw [one_div, Complex.inv_im, neg_div, neg_eq_zero, div_eq_zero_iff] at him
    exact him.resolve_right (by simpa [Complex.normSq_eq_zero] using hz0)
  · intro h z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    rw [coeffRev_aeval_complex hdeg hz0, mul_eq_zero] at hz
    rcases hz with hzm | hinv
    · exact absurd (eq_zero_of_pow_eq_zero hzm) hz0
    · have him := h (1 / z) hinv
      rw [one_div, Complex.inv_im, neg_div, neg_eq_zero, div_eq_zero_iff] at him
      exact him.resolve_right (by simpa [Complex.normSq_eq_zero] using hz0)

lemma polarDeriv_coeff (m : ℕ) (f : Polynomial ℝ) (k : ℕ) :
    (polarDeriv m f).coeff k = ((m : ℝ) - (k : ℝ)) * f.coeff k := by
  unfold polarDeriv
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  rcases k with _ | k
  · simp
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

lemma polarDeriv_natDegree_le {m : ℕ} (hm : 1 ≤ m) {f : Polynomial ℝ} (hdeg : f.natDegree ≤ m) :
    (polarDeriv m f).natDegree ≤ m - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro k hk
  rw [polarDeriv_coeff]
  by_cases hkm : k = m
  · subst hkm; simp
  · have hlt : m < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt), mul_zero]

lemma polarDeriv_eq_coeffRev_deriv {m : ℕ} (hm : 1 ≤ m) {f : Polynomial ℝ}
    (hdeg : f.natDegree ≤ m) :
    polarDeriv m f = coeffRev (m - 1) (coeffRev m f).derivative := by
  ext k
  rw [polarDeriv_coeff, coeffRev_coeff]
  by_cases hk : k ≤ m - 1
  · rw [ite_eq_left hk, Polynomial.coeff_derivative, coeffRev_coeff]
    have h1 : m - 1 - k + 1 ≤ m := by omega
    rw [ite_eq_left h1]
    have h2 : m - (m - 1 - k + 1) = k := by omega
    rw [h2]
    have h3 : ((m - 1 - k : ℕ) : ℝ) + 1 = (m : ℝ) - (k : ℝ) := by
      have : m - 1 - k + 1 = m - k := by omega
      have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [← hcast, ← this]; push_cast; ring
    rw [h3, mul_comm]
  · rw [ite_eq_right hk]
    by_cases hkm : k = m
    · subst hkm; simp
    · have hlt : m < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt), mul_zero]

/-! ### Section 2: Rolle's Theorem for Real Polynomials -/

lemma rolle_strict_between (p : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    ∃ c, a < c ∧ c < b ∧ p.derivative.eval c = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => p.eval t) (p.derivative.eval x) x :=
    fun x _ => p.hasDerivAt x
  obtain ⟨c, ⟨hca, hcb⟩, hc⟩ := exists_hasDerivAt_eq_zero hab hcont (ha.trans hb.symm) hderiv
  exact ⟨c, hca, hcb, hc⟩

lemma rolle_distinct_roots {k : ℕ} (p : Polynomial ℝ) (u : Fin k → ℝ) (hu : StrictMono u)
    (hroot : ∀ i, p.eval (u i) = 0) :
    ∃ v : Fin (k - 1) → ℝ, StrictMono v ∧ (∀ j, p.derivative.eval (v j) = 0) ∧
      ∀ (j : Fin (k - 1)) (i1 i2 : Fin k),
        i1.val = j.val → i2.val = j.val + 1 → u i1 < v j ∧ v j < u i2 := by
  have hex : ∀ j : Fin (k - 1),
      ∃ c, u ⟨j.val, by omega⟩ < c ∧ c < u ⟨j.val + 1, by omega⟩ ∧ p.derivative.eval c = 0 := by
    intro j
    exact rolle_strict_between p
      (hu (show (⟨j.val, by omega⟩ : Fin k) < ⟨j.val + 1, by omega⟩ by simp [Fin.lt_def]))
      (hroot _) (hroot _)
  choose v hv1 hv2 hvroot using hex
  refine ⟨v, ?_, hvroot, ?_⟩
  · intro j₁ j₂ hlt
    have hle : (⟨j₁.val + 1, by omega⟩ : Fin k) ≤ ⟨j₂.val, by omega⟩ := by
      simp [Fin.le_def]; omega
    exact lt_trans (hv2 j₁) (lt_of_le_of_lt (hu.monotone hle) (hv1 j₂))
  · intro j i1 i2 h1 h2
    have hi1 : i1 = ⟨j.val, by omega⟩ := Fin.ext h1
    have hi2 : i2 = ⟨j.val + 1, by omega⟩ := Fin.ext h2
    exact ⟨by simpa [hi1] using hv1 j, by simpa [hi2] using hv2 j⟩

lemma natDegree_derivative_real {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hp_ne : p ≠ 0 := by intro h0; subst h0; simp at hdeg
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := Polynomial.natDegree_derivative_le p
  have hge : p.natDegree - 1 ≤ p.derivative.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega]
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
    have hnat : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by
      have : p.natDegree - 1 + 1 = p.natDegree := by omega
      exact_mod_cast this
    rw [hnat]
    exact mul_ne_zero hlc (Nat.cast_ne_zero.mpr (by omega))
  omega

lemma isRealRooted_derivative {p : Polynomial ℝ} (hp : IsRealRooted p) :
    IsRealRooted p.derivative := by
  by_cases hdeg : p.natDegree ≤ 1
  · have h' : p.derivative.natDegree ≤ 0 := by
      have := Polynomial.natDegree_derivative_le p; omega
    exact isRealRooted_of_natDegree_le_one (by omega)
  have hp_ne : p ≠ 0 := by intro h; subst h; simp at hdeg
  have hdp_deg : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative_real (by omega)
  have hdp_ne : p.derivative ≠ 0 := by intro h0; rw [h0] at hdp_deg; simp at hdp_deg; omega
  rw [isRealRooted_iff_card_roots]
  have hle : p.derivative.roots.card ≤ p.derivative.natDegree := Polynomial.card_roots' _
  suffices hge : p.natDegree - 1 ≤ p.derivative.roots.card by omega
  let S : Finset ℝ := p.roots.toFinset
  let u : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let uf : Fin S.card → ℝ := fun i => (u i).val
  have huf_mono : StrictMono uf := fun i j hij => u.strictMono hij
  have huf_root : ∀ i, p.eval (uf i) = 0 := fun i =>
    (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp (u i).property)
  obtain ⟨v, hv_mono, hv_root, hv_between⟩ := rolle_distinct_roots p uf huf_mono huf_root
  have hv_not_mem : ∀ j : Fin (S.card - 1), v j ∉ S := by
    intro j hj
    let idx : Fin S.card := u.symm ⟨v j, hj⟩
    have hidx_eq : uf idx = v j := by simp [uf, idx]
    have ⟨hlo, hhi⟩ := hv_between j ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ rfl rfl
    rw [← hidx_eq] at hlo hhi
    have h1 : j.val < idx.val := huf_mono.lt_iff_lt.mp hlo
    have h2 : idx.val < j.val + 1 := huf_mono.lt_iff_lt.mp hhi
    omega
  let T : Finset ℝ := Finset.univ.image v
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    rcases Finset.mem_image.mp hxT with ⟨j, _, rfl⟩
    exact hv_not_mem j hx
  have hT_card : T.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hv_mono.injective, Finset.card_fin]
  have hsum_le : ∑ x ∈ S ∪ T, p.derivative.roots.count x ≤ p.derivative.roots.card := by
    calc
      ∑ x ∈ S ∪ T, p.derivative.roots.count x
          = ∑ x ∈ (S ∪ T) ∩ p.derivative.roots.toFinset, p.derivative.roots.count x := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_
            rw [Finset.mem_inter, not_and] at hnot
            exact Multiset.count_eq_zero.mpr (fun h => hnot hx (Multiset.mem_toFinset.mpr h))
      _ ≤ ∑ x ∈ p.derivative.roots.toFinset, p.derivative.roots.count x :=
            Finset.sum_le_sum_of_subset Finset.inter_subset_right
      _ = p.derivative.roots.card := Multiset.toFinset_sum_count_eq p.derivative.roots
  rw [Finset.sum_union hdisj] at hsum_le
  have hS_bound : ∑ x ∈ S, (p.roots.count x - 1) ≤ ∑ x ∈ S, p.derivative.roots.count x := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Polynomial.count_roots, Polynomial.count_roots]
    exact Polynomial.rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x hdp_ne
  have hT_bound : T.card ≤ ∑ x ∈ T, p.derivative.roots.count x := by
    calc
      T.card = ∑ _x ∈ T, 1 := by simp
      _ ≤ ∑ x ∈ T, p.derivative.roots.count x := by
        refine Finset.sum_le_sum fun x hxT => ?_
        rcases Finset.mem_image.mp hxT with ⟨j, _, rfl⟩
        exact Nat.one_le_iff_ne_zero.mpr
          (Multiset.count_pos.mpr ((Polynomial.mem_roots hdp_ne).mpr (hv_root j))).ne'
  have hS_sum : ∑ x ∈ S, (p.roots.count x - 1) + S.card = p.roots.card := by
    have h1 : ∑ x ∈ S, (p.roots.count x - 1) + ∑ _x ∈ S, 1 = ∑ x ∈ S, p.roots.count x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hpos : 1 ≤ p.roots.count x :=
        Nat.one_le_iff_ne_zero.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)).ne'
      omega
    have h2 : ∑ x ∈ S, p.roots.count x = p.roots.card := Multiset.toFinset_sum_count_eq p.roots
    rw [Finset.sum_const, smul_eq_mul, mul_one, h2] at h1
    exact h1
  have hpr_card : p.roots.card = p.natDegree := isRealRooted_iff_card_roots.mp hp
  have hS_pos : 1 ≤ S.card := by
    by_contra h0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hre : p.roots = 0 := Multiset.toFinset_eq_empty.mp hSe
    rw [hre] at hpr_card; simp at hpr_card; omega
  omega

lemma isRealRooted_polarDeriv {m : ℕ} (hm : 1 ≤ m) {f : Polynomial ℝ}
    (hdeg : f.natDegree ≤ m) (hf : IsRealRooted f) :
    IsRealRooted (polarDeriv m f) := by
  rw [polarDeriv_eq_coeffRev_deriv hm hdeg]
  have hrev_deg : (coeffRev m f).derivative.natDegree ≤ m - 1 :=
    le_trans (Polynomial.natDegree_derivative_le _)
      (Nat.sub_le_sub_right (coeffRev_natDegree_le m f) 1)
  rw [isRealRooted_coeffRev hrev_deg]
  exact isRealRooted_derivative ((isRealRooted_coeffRev hdeg).mpr hf)

/-! ### Section 3: Hurwitz Closedness, Multiple-Root Limits, & Perturbation Instability -/

private lemma exists_unit_circle_factorization {d : ℕ} {p : Polynomial ℝ}
    (hdeg : p.natDegree ≤ d) (hp : IsRealRooted p) :
    ∃ (lam : ℝ) (ab : Fin d → ℝ × ℝ),
      (∀ i, (ab i).1 ^ 2 + (ab i).2 ^ 2 = 1) ∧
      p = C lam * ∏ i : Fin d, (C (ab i).1 * X - C (ab i).2) := by
  by_cases hp0 : p = 0
  · refine ⟨0, fun _ => (1, 0), fun _ => by norm_num, by simp [hp0]⟩
  have heq := isRealRooted_eq_C_mul_prod_roots hp
  have hcard : p.roots.card = p.natDegree := isRealRooted_iff_card_roots.mp hp
  let l := p.roots.toList
  have hl_len : l.length = p.natDegree := by simp [l, hcard]
  let ab : Fin d → ℝ × ℝ := fun i =>
    if hi : i.val < l.length then
      let r := l.get ⟨i.val, hi⟩
      let s := Real.sqrt (1 + r ^ 2)
      (1 / s, r / s)
    else (0, -1)
  let scale : ℝ := ∏ i : Fin d,
    if hi : i.val < l.length then Real.sqrt (1 + (l.get ⟨i.val, hi⟩) ^ 2) else 1
  refine ⟨p.leadingCoeff * scale, ab, ?_, ?_⟩
  · intro i
    dsimp only [ab]
    split_ifs with hi
    · set r := l.get ⟨i.val, hi⟩
      have hpos : 0 < 1 + r ^ 2 := by positivity
      have hs : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq : (Real.sqrt (1 + r ^ 2)) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hs]
      linarith
    · norm_num
  · rw [map_mul, mul_assoc]
    have hprod : C scale * ∏ i : Fin d, (C (ab i).1 * X - C (ab i).2) =
        (p.roots.map (fun r => X - C r)).prod := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      have hterm : ∀ i : Fin d,
          C (if hi : i.val < l.length then Real.sqrt (1 + (l.get ⟨i.val, hi⟩) ^ 2) else 1) *
            (C (ab i).1 * X - C (ab i).2) =
          if hi : i.val < l.length then X - C (l.get ⟨i.val, hi⟩) else 1 := by
        intro i
        dsimp only [ab]
        split_ifs with hi
        · set r := l.get ⟨i.val, hi⟩
          have hpos : 0 < 1 + r ^ 2 := by positivity
          have hs : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          rw [mul_sub, ← mul_assoc, ← map_mul, ← map_mul, mul_one_div_cancel hs,
            mul_div_cancel₀ _ hs, map_one, one_mul]
        · simp
      simp_rw [hterm]
      have hlist : (p.roots.map (fun r => X - C r)).prod =
          (l.map (fun r => X - C r)).prod := by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      have hlist_fin : ∀ (xs : List (Polynomial ℝ)),
          xs.prod = ∏ i : Fin xs.length, xs.get i := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.prod_cons, ih]
          exact (Fin.prod_univ_succ (fun i : Fin (xs.length + 1) => (x :: xs).get i)).symm
      rw [hlist, hlist_fin]
      have hfin : (∏ i : Fin d, if hi : i.val < l.length then X - C (l.get ⟨i.val, hi⟩) else 1) =
          ∏ i : Fin l.length, (X - C (l.get i)) := by
        have hlen_le : l.length ≤ d := by omega
        rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun i : Fin d => i.val < l.length))
          (Finset.subset_univ _)]
        · refine Finset.prod_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
            (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
        · intro i _ hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi]
      rw [hfin]
      refine Finset.prod_bij (fun i _ => ⟨i.val, by simp⟩) (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by simpa using j.isLt⟩, Finset.mem_univ _, rfl⟩)
        (fun i _ => by simp)
    rw [hprod]
    exact heq

/-- Hurwitz's theorem (closedness of real-rootedness, allowing degree drop). -/
theorem hurwitz_real_rooted_limit {d : ℕ} {P : ℕ → Polynomial ℝ} {L : Polynomial ℝ}
    (hdegP : ∀ m, (P m).natDegree ≤ d)
    (hdegL : L.natDegree ≤ d)
    (hreal : ∀ m, IsRealRooted (P m))
    (hlim : ∀ k ≤ d, Tendsto (fun m => (P m).coeff k) atTop (𝓝 (L.coeff k))) :
    IsRealRooted L := by
  by_cases hL0 : L = 0
  · subst hL0; exact isRealRooted_zero
  have hfac : ∀ m, ∃ (lam : ℝ) (ab : Fin d → ℝ × ℝ),
      (∀ i, (ab i).1 ^ 2 + (ab i).2 ^ 2 = 1) ∧
      P m = C lam * ∏ i : Fin d, (C (ab i).1 * X - C (ab i).2) :=
    fun m => exists_unit_circle_factorization (hdegP m) (hreal m)
  choose lam ab hab_unit hPm_eq using hfac
  let S1 : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}
  have hS1_compact : IsCompact S1 := by
    have hclosed : IsClosed S1 :=
      isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    have hbdd : Bornology.IsBounded S1 := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
      refine ⟨1, fun p hp => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      have h1 : |p.1| ≤ 1 := by
        have hsq : |p.1| ^ 2 ≤ 1 := by
          rw [sq_abs]
          have hmem : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
          nlinarith [sq_nonneg p.2]
        nlinarith [abs_nonneg p.1]
      have h2 : |p.2| ≤ 1 := by
        have hsq : |p.2| ^ 2 ≤ 1 := by
          rw [sq_abs]
          have hmem : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
          nlinarith [sq_nonneg p.1]
        nlinarith [abs_nonneg p.2]
      exact max_le h1 h2
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hK_compact : IsCompact (Set.pi Set.univ (fun _ : Fin d => S1)) :=
    isCompact_univ_pi (fun _ => hS1_compact)
  obtain ⟨ab₀, hab₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    hK_compact.tendsto_subseq (fun m => fun i _ => hab_unit m i)
  let Qm : ℕ → Polynomial ℝ := fun m => ∏ i : Fin d, (C (ab m i).1 * X - C (ab m i).2)
  let Q : Polynomial ℝ := ∏ i : Fin d, (C (ab₀ i).1 * X - C (ab₀ i).2)
  have hQ_ne : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    have hunit : (ab₀ i).1 ^ 2 + (ab₀ i).2 ^ 2 = 1 := hab₀_mem i (Set.mem_univ i)
    intro h0
    have hc1 := congrArg (fun q => q.coeff 1) h0
    have hc0 := congrArg (fun q => q.coeff 0) h0
    simp at hc1 hc0
    nlinarith
  have hQ_real : IsRealRooted Q :=
    isRealRooted_prod Finset.univ _ (fun i _ => isRealRooted_C_mul_X_sub_C _ _)
  have hprod_lim : ∀ (s : Finset (Fin d)) (k : ℕ),
      Tendsto (fun m => (∏ i ∈ s, (C (ab (φ m) i).1 * X - C (ab (φ m) i).2)).coeff k) atTop
        (𝓝 ((∏ i ∈ s, (C (ab₀ i).1 * X - C (ab₀ i).2)).coeff k)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro k; simp
    | insert a s ha ih =>
      intro k
      simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine tendsto_finsetSum _ fun pq _ => ?_
      have hlin : Tendsto (fun m => (C (ab (φ m) a).1 * X - C (ab (φ m) a).2).coeff pq.1) atTop
          (𝓝 ((C (ab₀ a).1 * X - C (ab₀ a).2).coeff pq.1)) := by
        have hcomp := (continuous_apply a).continuousAt.tendsto.comp hφ_lim
        rcases pq.1 with _ | _ | n
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_zero,
            ite_eq_right (by decide : ¬ (0 : ℕ) = 1), zero_sub]
          exact continuous_snd.neg.continuousAt.tendsto.comp hcomp
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ, sub_zero]
          exact continuous_fst.continuousAt.tendsto.comp hcomp
        · simp
      exact hlin.mul (ih pq.2)
  have hQ_deg : Q.natDegree ≤ d := by
    calc
      Q.natDegree ≤ ∑ i : Fin d, (C (ab₀ i).1 * X - C (ab₀ i).2).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin d, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
      _ = d := by simp
  obtain ⟨k₀, hk₀_ne⟩ : ∃ k₀, Q.coeff k₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hQ_ne (Polynomial.ext fun k => hall k)
  have hk₀_le : k₀ ≤ d := by
    by_contra hgt
    exact hk₀_ne (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg (not_le.mp hgt)))
  have hPφ_lim : ∀ k ≤ d, Tendsto (fun m => (P (φ m)).coeff k) atTop (𝓝 (L.coeff k)) :=
    fun k hk => (hlim k hk).comp hφ_mono.tendsto_atTop
  have hlam_lim : Tendsto (fun m => lam (φ m)) atTop (𝓝 (L.coeff k₀ / Q.coeff k₀)) := by
    have hnum := hPφ_lim k₀ hk₀_le
    have hden := hprod_lim Finset.univ k₀
    have hdiv := hnum.div hden hk₀_ne
    refine hdiv.congr' ?_
    have hev : ∀ᶠ m in atTop, (Qm (φ m)).coeff k₀ ≠ 0 := hden.eventually_ne hk₀_ne
    filter_upwards [hev] with m hm
    change (P (φ m)).coeff k₀ / (Qm (φ m)).coeff k₀ = lam (φ m)
    have hcoeff : (P (φ m)).coeff k₀ = lam (φ m) * (Qm (φ m)).coeff k₀ := by
      rw [hPm_eq (φ m), Polynomial.coeff_C_mul]
    rw [hcoeff, mul_div_cancel_right₀ _ hm]
  have hL_eq : L = C (L.coeff k₀ / Q.coeff k₀) * Q := by
    ext k
    rw [Polynomial.coeff_C_mul]
    by_cases hk : k ≤ d
    · have h1 := hPφ_lim k hk
      have h2 : Tendsto (fun m => (P (φ m)).coeff k) atTop
          (𝓝 ((L.coeff k₀ / Q.coeff k₀) * Q.coeff k)) := by
        have hmul := hlam_lim.mul (hprod_lim Finset.univ k)
        refine hmul.congr fun m => ?_
        rw [hPm_eq (φ m), Polynomial.coeff_C_mul]
      exact tendsto_nhds_unique h1 h2
    · have hLk : L.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegL (not_le.mp hk))
      have hQk : Q.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg (not_le.mp hk))
      rw [hLk, hQk, mul_zero]
  rw [hL_eq]
  exact isRealRooted_mul (isRealRooted_C _) hQ_real

private lemma monic_quad_real (a b : ℝ) : (X ^ 2 - C a * X + C b : Polynomial ℝ).Monic := by
  have h1 : (X ^ 2 - C a * X : Polynomial ℝ).natDegree = 2 := by
    have hdeg1 : (C a * X : Polynomial ℝ).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]
    simp
  have hmon1 : (X ^ 2 - C a * X : Polynomial ℝ).Monic := by
    refine Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2) ?_
    calc (C a * X : Polynomial ℝ).degree
        ≤ (C a * X : Polynomial ℝ).natDegree := Polynomial.degree_le_natDegree
      _ ≤ 1 := by exact_mod_cast (le_trans Polynomial.natDegree_mul_le (by simp) : (C a * X : Polynomial ℝ).natDegree ≤ 1)
      _ < (X ^ 2 : Polynomial ℝ).degree := by simp
  refine Polynomial.Monic.add_of_left hmon1 ?_
  calc (C b : Polynomial ℝ).degree ≤ 0 := Polynomial.degree_C_le
    _ < (X ^ 2 - C a * X : Polynomial ℝ).degree := by
        rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at h1; simp at h1), h1]
        norm_num

private lemma natDegree_quad_real (a b : ℝ) : (X ^ 2 - C a * X + C b : Polynomial ℝ).natDegree = 2 := by
  have h1 : (X ^ 2 - C a * X : Polynomial ℝ).natDegree = 2 := by
    have hdeg1 : (C a * X : Polynomial ℝ).natDegree ≤ 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp)
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]
    simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1, Polynomial.natDegree_C]; omega), h1]

/-- Hurwitz multiple-root / non-real root limit via elementary monic quadratic division. -/
theorem hurwitz_nonreal_limit {d : ℕ} {P : ℕ → Polynomial ℝ} {L : Polynomial ℝ}
    (hdegP : ∀ m, (P m).natDegree ≤ d)
    (hdegL : L.natDegree ≤ d)
    (hlim : ∀ k ≤ d, Tendsto (fun m => (P m).coeff k) atTop (𝓝 (L.coeff k)))
    {z : ℕ → ℂ} {w : ℂ}
    (hz_im : ∀ m, (z m).im ≠ 0)
    (hz_root : ∀ m, Polynomial.aeval (z m) (P m) = 0)
    (hz_lim : Tendsto z atTop (𝓝 w)) :
    (w.im ≠ 0 ∧ Polynomial.aeval w L = 0) ∨
    (w.im = 0 ∧ L.eval w.re = 0 ∧ L.derivative.eval w.re = 0) := by
  let qm : ℕ → Polynomial ℝ := fun m =>
    X ^ 2 - C (2 * (z m).re) * X + C (Complex.normSq (z m))
  let q₀ : Polynomial ℝ :=
    X ^ 2 - C (2 * w.re) * X + C (Complex.normSq w)
  have hqm_dvd : ∀ m, qm m ∣ P m := by
    intro m
    have hmonic : (qm m).Monic := monic_quad_real _ _
    have hdiv_C : (qm m).map (algebraMap ℝ ℂ) ∣ (P m).map (algebraMap ℝ ℂ) := by
      have hfac : (qm m).map (algebraMap ℝ ℂ) =
          (X - C (z m)) * (X - C (starRingEnd ℂ (z m))) := by
        simp only [qm, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        have hsum : (z m) + starRingEnd ℂ (z m) = algebraMap ℝ ℂ (2 * (z m).re) := by
          apply Complex.ext <;> simp [two_mul]
        have hmul : (z m) * starRingEnd ℂ (z m) = algebraMap ℝ ℂ (Complex.normSq (z m)) :=
          Complex.mul_conj (z m)
        rw [← hsum, ← hmul, map_add, map_mul]
        ring
      rw [hfac]
      have hr1 : ((P m).map (algebraMap ℝ ℂ)).IsRoot (z m) := by
        rw [Polynomial.IsRoot]
        have h1 := hz_root m
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h1
        exact h1
      have hr2 : ((P m).map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ (z m)) := by
        have hconj := congrArg (starRingEnd ℂ) (hz_root m)
        simp only [map_zero] at hconj
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hconj
        have hfix : Polynomial.eval (starRingEnd ℂ (z m)) ((P m).map (algebraMap ℝ ℂ)) =
            starRingEnd ℂ (Polynomial.eval (z m) ((P m).map (algebraMap ℝ ℂ))) := by
          rw [Polynomial.eval_map, Polynomial.eval_map]
          have hhom := Polynomial.hom_eval₂ (P m) (algebraMap ℝ ℂ) (starRingEnd ℂ) (z m)
          have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext x; simp
          rw [hcomp] at hhom
          exact hhom.symm
        rw [Polynomial.IsRoot, hfix]; exact hconj
      have hne : z m ≠ starRingEnd ℂ (z m) := by
        intro heq; have him := congrArg Complex.im heq; simp at him; exact hz_im m (by linarith)
      have hcop : IsCoprime (X - C (z m)) (X - C (starRingEnd ℂ (z m))) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr hr1) (Polynomial.dvd_iff_isRoot.mpr hr2)
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmonic]
    have hmod_map : ((P m) %ₘ (qm m)).map (algebraMap ℝ ℂ) = 0 := by
      rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hmonic,
        Polynomial.modByMonic_eq_zero_iff_dvd (hmonic.map _)]
      exact hdiv_C
    exact Polynomial.map_injective _ Complex.ofReal_injective (by rw [hmod_map, Polynomial.map_zero])
  choose Q hPQ using hqm_dvd
  have hQ_deg : ∀ m, (Q m).natDegree ≤ d - 2 := by
    intro m
    by_cases hQ0 : Q m = 0
    · simp [hQ0]
    have hqm_deg : (qm m).natDegree = 2 := natDegree_quad_real _ _
    have hqm_ne : qm m ≠ 0 := by intro h0; rw [h0] at hqm_deg; simp at hqm_deg
    have hmul_deg := Polynomial.natDegree_mul hqm_ne hQ0
    rw [← hPQ m, hqm_deg] at hmul_deg
    have := hdegP m; omega
  have hQ_lim_exists : ∀ j : ℕ, ∃ c : ℝ, Tendsto (fun m => (Q m).coeff (d - j)) atTop (𝓝 c) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j < 2
      · refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)⟩
        symm
        by_cases hd2 : d < 2
        · have hQ0 : Q m = 0 := by
            by_contra hne
            have hqm_deg : (qm m).natDegree = 2 := natDegree_quad_real _ _
            have hqm_ne : qm m ≠ 0 := by intro h0; rw [h0] at hqm_deg; simp at hqm_deg
            have := Polynomial.natDegree_mul hqm_ne hne
            rw [← hPQ m, hqm_deg] at this; have := hdegP m; omega
          simp [hQ0]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQ_deg m) (by omega))
      · by_cases hjd : d < j
        · obtain ⟨c, hc⟩ := ih d (by omega)
          have hsub : d - j = d - d := by omega
          exact ⟨c, by simpa [hsub] using hc⟩
        · obtain ⟨c1, hc1⟩ := ih (j - 1) (by omega)
          obtain ⟨c2, hc2⟩ := ih (j - 2) (by omega)
          have hP_lim := hlim (d - j + 2) (by omega)
          have hre_lim : Tendsto (fun m => 2 * (z m).re) atTop (𝓝 (2 * w.re)) :=
            (Complex.continuous_re.continuousAt.tendsto.comp hz_lim).const_mul 2
          have hns_lim : Tendsto (fun m => Complex.normSq (z m)) atTop (𝓝 (Complex.normSq w)) :=
            Complex.continuous_normSq.continuousAt.tendsto.comp hz_lim
          refine ⟨L.coeff (d - j + 2) + 2 * w.re * c1 - Complex.normSq w * c2, ?_⟩
          have hcomb := (hP_lim.add (hre_lim.mul hc1)).sub (hns_lim.mul hc2)
          refine hcomb.congr fun m => ?_
          have hcoeff := congrArg (fun p => p.coeff (d - j + 2)) (hPQ m)
          have hqm_mul : (qm m * Q m).coeff (d - j + 2) =
              (Q m).coeff (d - j) - 2 * (z m).re * (Q m).coeff (d - j + 1) +
                Complex.normSq (z m) * (Q m).coeff (d - j + 2) := by
            have hX2 : (X ^ 2 * Q m).coeff (d - j + 2) = (Q m).coeff (d - j) := by
              exact Polynomial.coeff_X_pow_mul (Q m) 2 (d - j)
            have hX1 : (C (2 * (z m).re) * X * Q m).coeff (d - j + 2) =
                2 * (z m).re * (Q m).coeff (d - j + 1) := by
              rw [mul_assoc, Polynomial.coeff_C_mul, show d - j + 2 = (d - j + 1) + 1 by omega,
                Polynomial.coeff_X_mul]
            have hX0 : (C (Complex.normSq (z m)) * Q m).coeff (d - j + 2) =
                Complex.normSq (z m) * (Q m).coeff (d - j + 2) := Polynomial.coeff_C_mul _
            simp only [qm, add_mul, sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub]
            rw [hX2, hX1, hX0]
          rw [hqm_mul] at hcoeff
          have hs1 : d - (j - 1) = d - j + 1 := by omega
          have hs2 : d - (j - 2) = d - j + 2 := by omega
          rw [hs1, hs2]
          linarith
  choose cQ hcQ using hQ_lim_exists
  let Q₀ : Polynomial ℝ := ∑ k ∈ Finset.range (d + 1), C (cQ (d - k)) * X ^ k
  have hQ₀_coeff : ∀ k ≤ d, Tendsto (fun m => (Q m).coeff k) atTop (𝓝 (Q₀.coeff k)) := by
    intro k hk
    have hcoeff : Q₀.coeff k = cQ (d - k) := by
      unfold Q₀
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; exact ite_eq_right (Ne.symm hb)
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [hcoeff]
    have hsub : d - (d - k) = k := Nat.sub_sub_self hk
    simpa [hsub] using hcQ (d - k)
  have hL_eq : L = q₀ * Q₀ := by
    ext k
    by_cases hk : k ≤ d
    · have h1 := hlim k hk
      have h2 : Tendsto (fun m => (P m).coeff k) atTop (𝓝 ((q₀ * Q₀).coeff k)) := by
        simp_rw [hPQ, Polynomial.coeff_mul]
        refine tendsto_finsetSum _ fun pq hpq => ?_
        have hpq2 : pq.2 ≤ d := by have := Finset.mem_antidiagonal.mp hpq; omega
        have hq_lim : Tendsto (fun m => (qm m).coeff pq.1) atTop (𝓝 (q₀.coeff pq.1)) := by
          rcases pq.1 with _ | _ | _ | n
          · simp only [qm, q₀, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C_zero,
              show ((0 : ℕ) = 2) = False by decide, show ((0 : ℕ) = 1) = False by decide,
              ↓reduceIte, sub_zero, zero_add]
            exact Complex.continuous_normSq.continuousAt.tendsto.comp hz_lim
          · simp only [qm, q₀, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul_X, Polynomial.coeff_C_succ,
              show ((1 : ℕ) = 2) = False by decide, ↓reduceIte, add_zero, zero_sub]
            exact ((Complex.continuous_re.continuousAt.tendsto.comp hz_lim).const_mul 2).neg
          · simp [qm, q₀]
          · simp [qm, q₀]
        exact hq_lim.mul (hQ₀_coeff pq.2 hpq2)
      exact tendsto_nhds_unique h1 h2
    · have hLk : L.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegL (not_le.mp hk))
      have hQ₀_deg : Q₀.natDegree ≤ d - 2 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        by_cases hjd : j ≤ d
        · exact tendsto_nhds_unique (hQ₀_coeff j hjd)
            (tendsto_const_nhds.congr fun m =>
              (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hQ_deg m) hj)).symm)
        · unfold Q₀
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [Polynomial.coeff_C_mul_X_pow]
          have hbd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          exact ite_eq_right (by omega)
      have hq₀_deg : q₀.natDegree ≤ 2 := (natDegree_quad_real _ _).le
      have hrhs : (q₀ * Q₀).coeff k = 0 := by
        by_cases hd2 : d < 2
        · have hQ₀0 : Q₀ = 0 := by
            ext j
            by_cases hjd : j ≤ d
            · exact tendsto_nhds_unique (hQ₀_coeff j hjd)
                (tendsto_const_nhds.congr fun m => by
                  have hQ0 : Q m = 0 := by
                    by_contra hne
                    have hqm_deg : (qm m).natDegree = 2 := natDegree_quad_real _ _
                    have hqm_ne : qm m ≠ 0 := by intro h0; rw [h0] at hqm_deg; simp at hqm_deg
                    have := Polynomial.natDegree_mul hqm_ne hne
                    rw [← hPQ m, hqm_deg] at this; have := hdegP m; omega
                  simp [hQ0])
            · unfold Q₀
              rw [Polynomial.finsetSum_coeff]
              refine Finset.sum_eq_zero fun b hb => ?_
              rw [Polynomial.coeff_C_mul_X_pow]
              have hbd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
              exact ite_eq_right (by omega)
          simp [hQ₀0]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (le_trans Polynomial.natDegree_mul_le (by omega)) (not_le.mp hk))
      rw [hLk, hrhs]
  by_cases hw : w.im = 0
  · right
    have hq₀_sq : q₀ = (X - C w.re) ^ 2 := by
      have hns : Complex.normSq w = w.re ^ 2 := by simp [Complex.normSq_apply, hw, sq]
      simp only [q₀, hns, map_mul, map_ofNat, map_pow]
      ring
    refine ⟨hw, ?_, ?_⟩
    · rw [hL_eq, hq₀_sq]; simp
    · rw [hL_eq, hq₀_sq, Polynomial.derivative_mul, Polynomial.derivative_pow]; simp
  · left
    refine ⟨hw, ?_⟩
    rw [hL_eq, map_mul]
    have hq₀_zero : Polynomial.aeval w q₀ = 0 := by
      simp only [q₀, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      change w ^ 2 - (2 * w.re : ℂ) * w + (Complex.normSq w : ℂ) = 0
      apply Complex.ext <;> (simp [sq, Complex.normSq_apply]; ring)
    rw [hq₀_zero, zero_mul]

/-- `C a * X^m + C b` (`m ≥ 2`, `a, b ≠ 0`, and `0 < a * b` when `m` is even) is NOT real-rooted. -/
lemma not_isRealRooted_C_mul_X_pow_add_C {m : ℕ} (hm : 2 ≤ m) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (heven : Even m → 0 < a * b) :
    ¬ IsRealRooted (C a * X ^ m + C b) := by
  intro hreal
  set p := C a * X ^ m + C b
  have hp_deg : p.natDegree = m := by
    have h1 : (C a * X ^ m).natDegree = m := Polynomial.natDegree_C_mul_X_pow m a ha
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1, Polynomial.natDegree_C]; omega), h1]
  have hcard : p.roots.card = m := by rw [isRealRooted_iff_card_roots.mp hreal, hp_deg]
  have hp_ne : p ≠ 0 := by intro h0; rw [h0] at hp_deg; simp at hp_deg; omega
  by_cases hev : Even m
  · have hab := heven hev
    have hne : p.roots ≠ 0 := by intro h0; rw [h0] at hcard; simp at hcard; omega
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
    have hev0 : a * r ^ m + b = 0 := by simpa [p] using (Polynomial.mem_roots hp_ne).mp hr
    rcases hev with ⟨k, rfl⟩
    have hpow : 0 ≤ r ^ (k + k) := by rw [← two_mul, pow_mul]; positivity
    have hmul : a * (a * r ^ (k + k) + b) = a ^ 2 * r ^ (k + k) + a * b := by ring
    rw [hev0, mul_zero] at hmul
    nlinarith [sq_nonneg a]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    have hsub : p.roots.toFinset.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
      have h1 : a * r₁ ^ m + b = 0 := by
        simpa [p] using (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hr₁)
      have h2 : a * r₂ ^ m + b = 0 := by
        simpa [p] using (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hr₂)
      exact hodd.strictMono_pow.injective (mul_left_cancel₀ ha (by linarith))
    have hmul_le : ∀ r ∈ p.roots, p.roots.count r ≤ 1 := by
      intro r hr
      rw [Polynomial.count_roots]
      have hroot : a * r ^ m + b = 0 := by simpa [p] using (Polynomial.mem_roots hp_ne).mp hr
      have hr0 : r ≠ 0 := by
        intro h0; subst h0; rw [zero_pow (by omega), mul_zero, zero_add] at hroot; exact hb hroot
      have hdp : p.derivative.eval r ≠ 0 := by
        have hderiv : p.derivative = C (a * (m : ℝ)) * X ^ (m - 1) := by
          simp only [p, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
            zero_mul, add_zero, Polynomial.derivative_pow, Polynomial.derivative_X, map_mul]
          ring
        rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        exact mul_ne_zero (mul_ne_zero ha (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hr0)
      by_contra hgt
      have hdvd : (X - C r) ^ 2 ∣ p :=
        (Polynomial.le_rootMultiplicity_iff hp_ne).mp (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hder := congrArg (fun f => f.derivative.eval r) hq
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow] at hder
      exact hdp hder
    have hcard_le : p.roots.card ≤ 1 := by
      calc p.roots.card = ∑ r ∈ p.roots.toFinset, p.roots.count r :=
            (Multiset.toFinset_sum_count_eq p.roots).symm
        _ ≤ ∑ _r ∈ p.roots.toFinset, 1 :=
            Finset.sum_le_sum fun r hr => hmul_le r (Multiset.mem_toFinset.mp hr)
        _ = p.roots.toFinset.card := by simp
        _ ≤ 1 := hsub
    omega

/-! ### Section 4: Pólya–Schur Diagonal Sign Condition & One-Sign-Change Descartes Bound -/

theorem polya_schur_diag_signs {n d : ℕ} (hd : 2 ≤ d) (hnd : d ≤ n) (γ : ℕ → ℝ)
    (hpres : IsZeroSumPreserver n d (diagOp n d γ)) :
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k, 2 ≤ k → k ≤ d → 0 ≤ σ * γ k) ∨
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ k, 2 ≤ k → k ≤ d → 0 ≤ σ * ((-1 : ℝ) ^ k * γ k)) := by
  have hmem_zs : ∀ f : Polynomial ℝ, f.natDegree ≤ n - 2 → f ∈ polyZeroSum n := by
    intro f hdeg
    change f ∈ Polynomial.degreeLT ℝ (n + 1) ∧ f ∈ LinearMap.ker (Polynomial.lcoeff ℝ (n - 1))
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast (by omega : f.natDegree < n + 1))
    · rw [LinearMap.mem_ker, Polynomial.lcoeff_apply]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hno_gap : ∀ i j, 2 ≤ i → i + 2 ≤ j → j ≤ d → γ i ≠ 0 → γ j ≠ 0 →
      (∀ m, i < m → m < j → γ m = 0) → False := by
    intro i j hi hij hjd hgi hgj hmid
    set k := j - i
    have hk2 : 2 ≤ k := by omega
    let f : Polynomial ℝ := X ^ (n - j) * (X + 1) ^ k
    have hf_deg : f.natDegree ≤ n - 2 := by
      have h1 : ((X + 1 : Polynomial ℝ) ^ k).natDegree ≤ k := by
        rw [Polynomial.natDegree_pow]; simp
      have h2 : (X ^ (n - j) : Polynomial ℝ).natDegree = n - j := Polynomial.natDegree_X_pow _
      have h3 : f.natDegree ≤ (X ^ (n - j) : Polynomial ℝ).natDegree +
          ((X + 1 : Polynomial ℝ) ^ k).natDegree := Polynomial.natDegree_mul_le
      omega
    have hf_R : IsRealRooted f :=
      isRealRooted_mul (isRealRooted_pow isRealRooted_X _)
        (isRealRooted_pow (by simpa using isRealRooted_X_add_C 1) _)
    have hTf_R : IsRealRooted (diagOp n d γ f) := (hpres f (hmem_zs f hf_deg) hf_R).2
    have hbin_coeff : ∀ r, ((X + 1 : Polynomial ℝ) ^ k).coeff r =
        if r ≤ k then (Nat.choose k r : ℝ) else 0 := by
      intro r
      rw [add_pow]
      simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
      have hterm : ∀ b, (X ^ b * (Nat.choose k b : Polynomial ℝ)).coeff r =
          if b = r then (Nat.choose k b : ℝ) else 0 := by
        intro b
        rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h1 h2 <;> first | rfl | omega
      simp_rw [hterm]
      by_cases hrk : r ≤ k
      · rw [ite_eq_left hrk, Finset.sum_eq_single r]
        · simp
        · intro b _ hb; exact ite_eq_right hb
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right hrk]
        refine Finset.sum_eq_zero fun b hb => ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        exact ite_eq_right (by omega)
    have hf_coeff : ∀ r, f.coeff r = if n - j ≤ r ∧ r ≤ n - i then (Nat.choose k (r - (n - j)) : ℝ) else 0 := by
      intro r
      simp only [f, Polynomial.coeff_X_pow_mul']
      by_cases h1 : n - j ≤ r
      · rw [ite_eq_left h1, hbin_coeff]
        by_cases h2 : r ≤ n - i
        · rw [ite_eq_left (by omega), ite_eq_left ⟨h1, h2⟩]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    have hTf_eq : diagOp n d γ f = X ^ (d - j) * (C (γ i) * X ^ k + C (γ j)) := by
      unfold diagOp
      have hsum : ∑ r ∈ Finset.range (d + 1),
          (if r = 1 then 0 else C (γ r * f.coeff (n - r)) * X ^ (d - r)) =
          C (γ i) * X ^ (d - i) + C (γ j) * X ^ (d - j) := by
        rw [← Finset.sum_subset (s₁ := {i, j})
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))]
        · rw [Finset.sum_pair (by omega : i ≠ j), ite_eq_right (by omega : i ≠ 1), ite_eq_right (by omega : j ≠ 1)]
          rw [hf_coeff (n - i), ite_eq_left ⟨by omega, le_rfl⟩, show n - i - (n - j) = k by omega,
            Nat.choose_self, Nat.cast_one, mul_one]
          rw [hf_coeff (n - j), ite_eq_left ⟨le_rfl, by omega⟩, Nat.sub_self,
            Nat.choose_zero_right, Nat.cast_one, mul_one]
        · intro r hr hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          split_ifs with hr1
          · rfl
          · rw [hf_coeff (n - r)]
            split_ifs with hrange
            · have hrle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [hmid r (by omega) (by omega), zero_mul, map_zero, zero_mul]
            · simp
      rw [hsum, mul_add, ← mul_assoc, mul_comm (X ^ (d - j)) (C (γ i)), mul_assoc, ← pow_add,
        show d - j + k = d - i by omega, mul_comm (X ^ (d - j)) (C (γ j))]
    rw [hTf_eq] at hTf_R
    have hquad_ne : C (γ i) * X ^ k + C (γ j) ≠ 0 := by
      intro h0
      have h0' := congrArg (fun p => p.coeff 0) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_zero,
        Polynomial.coeff_zero] at h0'
      rw [ite_eq_right (by omega : (0 : ℕ) ≠ k), zero_add] at h0'
      exact hgj h0'
    have hfac_R : IsRealRooted (C (γ i) * X ^ k + C (γ j)) :=
      isRealRooted_of_dvd (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hquad_ne)
        (dvd_mul_left _ _) hTf_R
    by_cases hk2_eq : k = 2
    · have hle0 : γ i * γ j ≤ 0 := by
        by_contra hpos
        exact not_isRealRooted_C_mul_X_pow_add_C hk2 hgi hgj (fun _ => not_le.mp hpos) hfac_R
      let g : Polynomial ℝ := X ^ (n - j) * (X ^ 2 - 1)
      have hg_deg : g.natDegree ≤ n - 2 := by
        have h1 : (X ^ 2 - 1 : Polynomial ℝ).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
        calc g.natDegree ≤ (X ^ (n - j) : Polynomial ℝ).natDegree + (X ^ 2 - 1 : Polynomial ℝ).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ (n - j) + 2 := by simp; omega
          _ ≤ n - 2 := by omega
      have hg_R : IsRealRooted g := by
        have hfac : (X ^ 2 - 1 : Polynomial ℝ) = (X - 1) * (X + 1) := by ring
        rw [show g = X ^ (n - j) * ((X - 1) * (X + 1)) by simp [g, hfac]]
        exact isRealRooted_mul (isRealRooted_pow isRealRooted_X _)
          (isRealRooted_mul (by simpa using isRealRooted_X_sub_C 1) (by simpa using isRealRooted_X_add_C 1))
      have hTg_R : IsRealRooted (diagOp n d γ g) := (hpres g (hmem_zs g hg_deg) hg_R).2
      have hTg_eq : diagOp n d γ g = X ^ (d - j) * (C (γ i) * X ^ 2 + C (-γ j)) := by
        have hg_coeff : ∀ r, g.coeff r = (if r = n - i then 1 else 0) - (if r = n - j then 1 else 0) := by
          intro r
          have : g = X ^ (n - i) - X ^ (n - j) := by
            simp only [g, mul_sub, mul_one, ← pow_add, show n - j + 2 = n - i by omega]
          rw [this, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
        unfold diagOp
        have hsum : ∑ r ∈ Finset.range (d + 1),
            (if r = 1 then 0 else C (γ r * g.coeff (n - r)) * X ^ (d - r)) =
            C (γ i) * X ^ (d - i) + C (-γ j) * X ^ (d - j) := by
          rw [← Finset.sum_subset (s₁ := {i, j})
            (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))]
          · rw [Finset.sum_pair (by omega : i ≠ j), ite_eq_right (by omega : i ≠ 1), ite_eq_right (by omega : j ≠ 1)]
            rw [hg_coeff (n - i), ite_eq_left rfl, ite_eq_right (by omega), sub_zero, mul_one]
            rw [hg_coeff (n - j), ite_eq_right (by omega), ite_eq_left rfl, zero_sub, mul_neg_one]
          · intro r hr hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            split_ifs with hr1
            · rfl
            · have hrle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [hg_coeff (n - r), ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero,
                map_zero, zero_mul]
        rw [hsum, mul_add, ← mul_assoc, mul_comm (X ^ (d - j)) (C (γ i)), mul_assoc, ← pow_add,
          show d - j + 2 = d - i by omega, mul_comm (X ^ (d - j)) (C (-γ j))]
      rw [hTg_eq] at hTg_R
      have hfac2_R : IsRealRooted (C (γ i) * X ^ 2 + C (-γ j)) :=
        isRealRooted_of_dvd (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by
          intro h0; have := congrArg (fun p => p.coeff 0) h0; simp at this; exact hgj this))
          (dvd_mul_left _ _) hTg_R
      have hge0 : 0 ≤ γ i * γ j := by
        by_contra hneg
        exact not_isRealRooted_C_mul_X_pow_add_C le_rfl hgi (neg_ne_zero.mpr hgj)
          (fun _ => by nlinarith) hfac2_R
      exact mul_ne_zero hgi hgj (le_antisymm hle0 hge0)
    · have hk3 : 3 ≤ k := by omega
      set p := C (γ i) * X ^ k + C (γ j)
      have hp_deg : p.natDegree = k := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_C_mul_X_pow k (γ i) hgi
        · rw [Polynomial.natDegree_C_mul_X_pow k (γ i) hgi, Polynomial.natDegree_C]; omega
      have hp_ne : p ≠ 0 := by intro h0; rw [h0] at hp_deg; simp at hp_deg; omega
      have hcard : p.roots.card = k := by rw [isRealRooted_iff_card_roots.mp hfac_R, hp_deg]
      have hfin_le : p.roots.toFinset.card ≤ 2 := by
        have hpos_le : (p.roots.toFinset.filter (fun r => 0 ≤ r)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
          rw [Finset.mem_filter] at hr₁ hr₂
          have h1 : γ i * r₁ ^ k + γ j = 0 := by
            simpa [p] using (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hr₁.1)
          have h2 : γ i * r₂ ^ k + γ j = 0 := by
            simpa [p] using (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hr₂.1)
          have hpow : r₁ ^ k = r₂ ^ k := mul_left_cancel₀ hgi (by linarith)
          exact (pow_left_inj₀ hr₁.2 hr₂.2 (by omega : k ≠ 0)).mp hpow
        have hneg_le : (p.roots.toFinset.filter (fun r => ¬ (0 ≤ r))).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
          rw [Finset.mem_filter] at hr₁ hr₂
          have h1 : γ i * r₁ ^ k + γ j = 0 := by
            simpa [p] using (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hr₁.1)
          have h2 : γ i * r₂ ^ k + γ j = 0 := by
            simpa [p] using (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hr₂.1)
          have hpow : r₁ ^ k = r₂ ^ k := mul_left_cancel₀ hgi (by linarith)
          have hpow' : (-r₁) ^ k = (-r₂) ^ k := by
            rw [neg_eq_neg_one_mul r₁, neg_eq_neg_one_mul r₂, mul_pow, mul_pow, hpow]
          have hr1_neg : 0 ≤ -r₁ := by linarith [not_le.mp hr₁.2]
          have hr2_neg : 0 ≤ -r₂ := by linarith [not_le.mp hr₂.2]
          have hneg_eq := (pow_left_inj₀ hr1_neg hr2_neg (by omega : k ≠ 0)).mp hpow'
          linarith
        have hsplit := Finset.card_filter_add_card_filter_not (s := p.roots.toFinset)
          (p := fun r => 0 ≤ r)
        omega
      have hmul_le : ∀ r ∈ p.roots, p.roots.count r ≤ 1 := by
        intro r hr
        rw [Polynomial.count_roots]
        have hroot : γ i * r ^ k + γ j = 0 := by simpa [p] using (Polynomial.mem_roots hp_ne).mp hr
        have hr0 : r ≠ 0 := by
          intro h0; subst h0; rw [zero_pow (by omega), mul_zero, zero_add] at hroot; exact hgj hroot
        have hdp : p.derivative.eval r ≠ 0 := by
          have hderiv : p.derivative = C (γ i * (k : ℝ)) * X ^ (k - 1) := by
            simp only [p, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
              zero_mul, add_zero, Polynomial.derivative_pow, Polynomial.derivative_X, map_mul]
            ring
          rw [hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          exact mul_ne_zero (mul_ne_zero hgi (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ hr0)
        by_contra hgt
        have hdvd : (X - C r) ^ 2 ∣ p :=
          (Polynomial.le_rootMultiplicity_iff hp_ne).mp (by omega)
        rcases hdvd with ⟨q, hq⟩
        have hder := congrArg (fun f => f.derivative.eval r) hq
        simp [Polynomial.derivative_mul, Polynomial.derivative_pow] at hder
        exact hdp hder
      have hcard_le : p.roots.card ≤ 2 := by
        calc p.roots.card = ∑ r ∈ p.roots.toFinset, p.roots.count r :=
              (Multiset.toFinset_sum_count_eq p.roots).symm
          _ ≤ ∑ _r ∈ p.roots.toFinset, 1 :=
              Finset.sum_le_sum fun r hr => hmul_le r (Multiset.mem_toFinset.mp hr)
          _ = p.roots.toFinset.card := by simp
          _ ≤ 2 := hfin_le
      omega
  have hstep2 : ∀ i, 2 ≤ i → i + 2 ≤ d → 0 ≤ γ i * γ (i + 2) := by
    intro i hi hid
    let g : Polynomial ℝ := X ^ (n - (i + 2)) * (X ^ 2 - 1)
    have hg_deg : g.natDegree ≤ n - 2 := by
      have h1 : (X ^ 2 - 1 : Polynomial ℝ).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
      calc g.natDegree ≤ (X ^ (n - (i + 2)) : Polynomial ℝ).natDegree + (X ^ 2 - 1 : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (n - (i + 2)) + 2 := by simp; omega
        _ ≤ n - 2 := by omega
    have hg_R : IsRealRooted g := by
      have hfac : (X ^ 2 - 1 : Polynomial ℝ) = (X - 1) * (X + 1) := by ring
      rw [show g = X ^ (n - (i + 2)) * ((X - 1) * (X + 1)) by simp [g, hfac]]
      exact isRealRooted_mul (isRealRooted_pow isRealRooted_X _)
        (isRealRooted_mul (by simpa using isRealRooted_X_sub_C 1) (by simpa using isRealRooted_X_add_C 1))
    have hTg_R : IsRealRooted (diagOp n d γ g) := (hpres g (hmem_zs g hg_deg) hg_R).2
    have hTg_eq : diagOp n d γ g = X ^ (d - (i + 2)) * (C (γ i) * X ^ 2 + C (-γ (i + 2))) := by
      have hg_coeff : ∀ r, g.coeff r = (if r = n - i then 1 else 0) - (if r = n - (i + 2) then 1 else 0) := by
        intro r
        have : g = X ^ (n - i) - X ^ (n - (i + 2)) := by
          simp only [g, mul_sub, mul_one, ← pow_add, show n - (i + 2) + 2 = n - i by omega]
        rw [this, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
      unfold diagOp
      have hsum : ∑ r ∈ Finset.range (d + 1),
          (if r = 1 then 0 else C (γ r * g.coeff (n - r)) * X ^ (d - r)) =
          C (γ i) * X ^ (d - i) + C (-γ (i + 2)) * X ^ (d - (i + 2)) := by
        rw [← Finset.sum_subset (s₁ := {i, i + 2})
          (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))]
        · rw [Finset.sum_pair (by omega : i ≠ i + 2), ite_eq_right (by omega : i ≠ 1),
            ite_eq_right (by omega : i + 2 ≠ 1)]
          rw [hg_coeff (n - i), ite_eq_left rfl, ite_eq_right (by omega), sub_zero, mul_one]
          rw [hg_coeff (n - (i + 2)), ite_eq_right (by omega), ite_eq_left rfl, zero_sub, mul_neg_one]
        · intro r hr hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          split_ifs with hr1
          · rfl
          · have hrle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            rw [hg_coeff (n - r), ite_eq_right (by omega), ite_eq_right (by omega), sub_self, mul_zero,
              map_zero, zero_mul]
      rw [hsum, mul_add, ← mul_assoc, mul_comm (X ^ (d - (i + 2))) (C (γ i)), mul_assoc, ← pow_add,
        show d - (i + 2) + 2 = d - i by omega, mul_comm (X ^ (d - (i + 2))) (C (-γ (i + 2)))]
    by_cases hgi : γ i = 0
    · simp [hgi]
    by_cases hgj : γ (i + 2) = 0
    · simp [hgj]
    rw [hTg_eq] at hTg_R
    have hfac_R : IsRealRooted (C (γ i) * X ^ 2 + C (-γ (i + 2))) :=
      isRealRooted_of_dvd (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by
        intro h0; have := congrArg (fun p => p.coeff 0) h0; simp at this; exact hgj this))
        (dvd_mul_left _ _) hTg_R
    by_contra hneg
    exact not_isRealRooted_C_mul_X_pow_add_C le_rfl hgi (neg_ne_zero.mpr hgj)
      (fun _ => by nlinarith) hfac_R
  classical
  let S := (Finset.Icc 2 d).filter (fun k => γ k ≠ 0)
  by_cases hS : S = ∅
  · left
    refine ⟨1, Or.inl rfl, fun k hk1 hk2 => ?_⟩
    have h0 : γ k = 0 := by
      by_contra hne
      have : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hne⟩
      rw [hS] at this; simp at this
    simp [h0]
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let a := S.min' hSne
  let b := S.max' hSne
  have ha_mem : a ∈ S := Finset.min'_mem S hSne
  have hb_mem : b ∈ S := Finset.max'_mem S hSne
  have ha_bounds : 2 ≤ a ∧ a ≤ d := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1
  have hb_bounds : 2 ≤ b ∧ b ≤ d := Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1
  have hga_ne : γ a ≠ 0 := (Finset.mem_filter.mp ha_mem).2
  have hgb_ne : γ b ≠ 0 := (Finset.mem_filter.mp hb_mem).2
  have hcontig : ∀ k, a ≤ k → k ≤ b → γ k ≠ 0 := by
    intro k hka hkb hgk0
    let Sleft := S.filter (fun m => m < k)
    let Sright := S.filter (fun m => k < m)
    have hka_lt : a < k := lt_of_le_of_ne hka (by intro h; subst h; exact hga_ne hgk0)
    have hkb_lt : k < b := lt_of_le_of_ne hkb (by intro h; subst h; exact hgb_ne hgk0)
    have hSL : Sleft.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha_mem, hka_lt⟩⟩
    have hSR : Sright.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb_mem, hkb_lt⟩⟩
    let i := Sleft.max' hSL
    let j := Sright.min' hSR
    have hi_mem := Finset.mem_filter.mp (Finset.max'_mem Sleft hSL)
    have hj_mem := Finset.mem_filter.mp (Finset.min'_mem Sright hSR)
    have hi_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hi_mem.1).1
    have hj_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hj_mem.1).1
    refine hno_gap i j hi_bounds.1 (by omega) hj_bounds.2 (Finset.mem_filter.mp hi_mem.1).2
      (Finset.mem_filter.mp hj_mem.1).2 fun m him hmj => ?_
    by_contra hgm
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgm⟩
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have := Finset.le_max' Sleft m (Finset.mem_filter.mpr ⟨hmS, hlt⟩); omega
    · exact hgm hgk0
    · have := Finset.min'_le Sright m (Finset.mem_filter.mpr ⟨hmS, hgt⟩); omega
  let σa : ℝ := if 0 < γ a then 1 else -1
  have hσa_val : σa = 1 ∨ σa = -1 := by unfold σa; split_ifs <;> simp
  have hσa_pos : 0 < σa * γ a := by
    unfold σa; split_ifs with h
    · linarith
    · have : γ a < 0 := lt_of_le_of_ne (not_lt.mp h) hga_ne; linarith
  by_cases hab : a = b
  · left
    refine ⟨σa, hσa_val, fun k hk1 hk2 => ?_⟩
    by_cases hka : k = a
    · subst hka; exact hσa_pos.le
    · have h0 : γ k = 0 := by
        by_contra hne
        have hmS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hne⟩
        have := Finset.min'_le S k hmS; have := Finset.le_max' S k hmS; omega
      simp [h0]
  have hab_lt : a + 1 ≤ b := by have := Finset.min'_le S b hb_mem; omega
  have hga1_ne : γ (a + 1) ≠ 0 := hcontig (a + 1) (by omega) hab_lt
  let σa1 : ℝ := if 0 < γ (a + 1) then 1 else -1
  have hσa1_pos : 0 < σa1 * γ (a + 1) := by
    unfold σa1; split_ifs with h
    · linarith
    · have : γ (a + 1) < 0 := lt_of_le_of_ne (not_lt.mp h) hga1_ne; linarith
  have hparity : ∀ t : ℕ, a + t ≤ b →
      (Even t → 0 < σa * γ (a + t)) ∧ (Odd t → 0 < σa1 * γ (a + t)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro hle
      rcases t with _ | _ | t
      · exact ⟨fun _ => by simpa using hσa_pos, fun h => by simp at h⟩
      · exact ⟨fun h => by simp at h, fun _ => by simpa using hσa1_pos⟩
      · have hprev := ih t (by omega) (by omega)
        have hst := hstep2 (a + t) (by omega) (by omega)
        have hgt_ne : γ (a + t) ≠ 0 := hcontig (a + t) (by omega) (by omega)
        have hgt2_ne : γ (a + t + 2) ≠ 0 := hcontig (a + t + 2) (by omega) (by omega)
        have hst_pos : 0 < γ (a + t) * γ (a + t + 2) :=
          lt_of_le_of_ne hst (mul_ne_zero hgt_ne hgt2_ne).symm
        constructor
        · intro hev
          have hevt : Even t := by rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          have hmul : 0 < (σa * γ (a + t)) * (γ (a + t) * γ (a + t + 2)) := mul_pos (hprev.1 hevt) hst_pos
          have heq : (σa * γ (a + t)) * (γ (a + t) * γ (a + t + 2)) =
              (γ (a + t)) ^ 2 * (σa * γ (a + t + 2)) := by ring
          rw [heq] at hmul
          exact pos_of_mul_pos_right hmul (sq_pos_of_ne_zero hgt_ne).le
        · intro hodd
          have hoddt : Odd t := by rcases hodd with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
          have hmul : 0 < (σa1 * γ (a + t)) * (γ (a + t) * γ (a + t + 2)) := mul_pos (hprev.2 hoddt) hst_pos
          have heq : (σa1 * γ (a + t)) * (γ (a + t) * γ (a + t + 2)) =
              (γ (a + t)) ^ 2 * (σa1 * γ (a + t + 2)) := by ring
          rw [heq] at hmul
          exact pos_of_mul_pos_right hmul (sq_pos_of_ne_zero hgt_ne).le
  by_cases hsame : σa = σa1
  · left
    refine ⟨σa, hσa_val, fun k hk1 hk2 => ?_⟩
    by_cases hgk : γ k = 0
    · simp [hgk]
    · have hmS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hgk⟩
      have hka := Finset.min'_le S k hmS; have hkb := Finset.le_max' S k hmS
      have hpar := hparity (k - a) (by omega)
      rw [show a + (k - a) = k by omega] at hpar
      rcases Nat.even_or_odd (k - a) with hev | hodd
      · exact (hpar.1 hev).le
      · rw [hsame]; exact (hpar.2 hodd).le
  · right
    have hopp : σa1 = -σa := by
      unfold σa σa1 at hsame ⊢
      split_ifs at hsame ⊢
      all_goals first | contradiction | norm_num
    let σ' : ℝ := (-1 : ℝ) ^ a * σa
    have hσ'_val : σ' = 1 ∨ σ' = -1 := by
      rcases neg_one_pow_eq_or ℝ a with h1 | h1 <;> rcases hσa_val with h2 | h2
      · left; simp [σ', h1, h2]
      · right; simp [σ', h1, h2]
      · right; simp [σ', h1, h2]
      · left; simp [σ', h1, h2]
    refine ⟨σ', hσ'_val, fun k hk1 hk2 => ?_⟩
    by_cases hgk : γ k = 0
    · simp [hgk]
    · have hmS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hgk⟩
      have hka := Finset.min'_le S k hmS; have hkb := Finset.le_max' S k hmS
      have hpar := hparity (k - a) (by omega)
      rw [show a + (k - a) = k by omega] at hpar
      have hpow : (-1 : ℝ) ^ a * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - a) := by
        rw [← pow_add, show a + k = 2 * a + (k - a) by omega, pow_add, pow_mul]; norm_num
      have hrew : σ' * ((-1 : ℝ) ^ k * γ k) = (-1 : ℝ) ^ (k - a) * (σa * γ k) := by
        simp only [σ']
        calc (-1 : ℝ) ^ a * σa * ((-1 : ℝ) ^ k * γ k)
            = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ k) * (σa * γ k) := by ring
          _ = (-1 : ℝ) ^ (k - a) * (σa * γ k) := by rw [hpow]
      rw [hrew]
      rcases Nat.even_or_odd (k - a) with hev | hodd
      · rw [hev.neg_one_pow, one_mul]; exact (hpar.1 hev).le
      · rw [hodd.neg_one_pow, neg_one_mul]
        have h2 := hpar.2 hodd; rw [hopp] at h2; linarith

/-- One-sign-change Descartes bound. -/
lemma descartes_at_most_one_pos_root {d : ℕ} (hd : 2 ≤ d) (g : Polynomial ℝ)
    (hdeg : g.natDegree ≤ d)
    (hc0 : 0 < g.coeff d) (hc1 : g.coeff (d - 1) = 0)
    (hrest : ∀ k, 2 ≤ k → k ≤ d → g.coeff (d - k) ≤ 0) :
    (g.roots.filter (fun r => 0 < r)).card ≤ 1 := by
  have hg_ne : g ≠ 0 := by intro h0; rw [h0] at hc0; simp at hc0
  by_cases hall0 : ∀ k, 2 ≤ k → k ≤ d → g.coeff (d - k) = 0
  · have hgeq : g = C (g.coeff d) * X ^ d := by
      ext j
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hj
      · subst hj; rfl
      · by_cases hjd : j ≤ d
        · by_cases hj1 : j = d - 1
          · subst hj1; exact hc1
          · simpa [Nat.sub_sub_self hjd] using hall0 (d - j) (by omega) (by omega)
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp hjd))
    have hfilt : g.roots.filter (fun r => 0 < r) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro r hr
      have hev : g.eval r = 0 := (Polynomial.mem_roots hg_ne).mp hr
      rw [hgeq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_eq_zero, pow_eq_zero_iff (by omega)] at hev
      rcases hev with h0 | rfl
      · linarith
      · exact not_lt.mpr le_rfl
    simp [hfilt]
  · push Not at hall0
    obtain ⟨k₀, hk₀2, hk₀d, hk₀ne⟩ := hall0
    have hk₀_neg : g.coeff (d - k₀) < 0 := lt_of_le_of_ne (hrest k₀ hk₀2 hk₀d) hk₀ne
    have hphi_eq : ∀ t : ℝ, 0 < t →
        g.eval t / t ^ d = g.coeff d + ∑ k ∈ Finset.Icc 2 d, g.coeff (d - k) * t ^ (-(k : ℤ)) := by
      intro t ht
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_div]
      rw [← Finset.sum_range_reflect (fun k => g.coeff k * t ^ k / t ^ d) (d + 1)]
      have hsplit : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Icc 2 d)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [show d + 1 - 1 - 0 = d by omega, show d + 1 - 1 - 1 = d - 1 by omega,
        mul_div_cancel_right₀ _ (pow_ne_zero d ht.ne'), hc1, zero_mul, zero_div, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      rw [show d + 1 - 1 - k = d - k by omega, mul_div_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ht.ne']
      congr 1; omega
    have hphi_mono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 < t₁ → t₁ < t₂ → g.eval t₁ / t₁ ^ d < g.eval t₂ / t₂ ^ d := by
      intro t₁ t₂ ht₁ hlt
      have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
      rw [hphi_eq t₁ ht₁, hphi_eq t₂ ht₂]
      refine add_lt_add_of_le_of_lt le_rfl ?_
      refine Finset.sum_lt_sum ?_ ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀2, hk₀d⟩, ?_⟩
      · intro k hk
        have hkn : g.coeff (d - k) ≤ 0 := hrest k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
        have hpow : t₂ ^ (-(k : ℤ)) ≤ t₁ ^ (-(k : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (pow_pos ht₁ k) (pow_le_pow_left₀ ht₁.le hlt.le k)
        nlinarith
      · have hpow : t₂ ^ (-(k₀ : ℤ)) < t₁ ^ (-(k₀ : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_strictAnti₀ (pow_pos ht₁ k₀) (pow_lt_pow_left₀ hlt ht₁.le (by omega))
        nlinarith
    have hsimple : ∀ r : ℝ, 0 < r → g.eval r = 0 → g.derivative.eval r ≠ 0 := by
      intro r hr hgr
      have hpol : (polarDeriv d g).eval r =
          ∑ k ∈ Finset.Icc 2 d, (k : ℝ) * g.coeff (d - k) * r ^ (d - k) := by
        have hpol_deg : (polarDeriv d g).natDegree ≤ d :=
          le_trans (polarDeriv_natDegree_le (by omega) hdeg) (Nat.sub_le d 1)
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hpol_deg)]
        rw [← Finset.sum_range_reflect (fun k => (polarDeriv d g).coeff k * r ^ k) (d + 1)]
        have hsplit : Finset.range (d + 1) = insert 0 (insert 1 (Finset.Icc 2 d)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [show d + 1 - 1 - 0 = d by omega, show d + 1 - 1 - 1 = d - 1 by omega,
          polarDeriv_coeff, sub_self, zero_mul, hc1, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
        rw [show d + 1 - 1 - k = d - k by omega]
        have : (d : ℝ) - ((d - k : ℕ) : ℝ) = (k : ℝ) := by rw [Nat.cast_sub hkd]; ring
        rw [this]
      have hpol_neg : (polarDeriv d g).eval r < 0 := by
        rw [hpol]
        have hneg : 0 < ∑ k ∈ Finset.Icc 2 d, -((k : ℝ) * g.coeff (d - k) * r ^ (d - k)) := by
          refine Finset.sum_pos' ?_ ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀2, hk₀d⟩, ?_⟩
          · intro k hk
            have h1 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have h2 : g.coeff (d - k) ≤ 0 := hrest k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
            have h3 : 0 ≤ r ^ (d - k) := pow_nonneg hr.le _
            have h12 : (k : ℝ) * g.coeff (d - k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 h2
            nlinarith [mul_nonpos_of_nonpos_of_nonneg h12 h3]
          · have h1 : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr (by omega)
            have h3 : 0 < r ^ (d - k₀) := pow_pos hr _
            have h12 : (k₀ : ℝ) * g.coeff (d - k₀) < 0 := mul_neg_of_pos_of_neg h1 hk₀_neg
            have h123 : (k₀ : ℝ) * g.coeff (d - k₀) * r ^ (d - k₀) < 0 := mul_neg_of_neg_of_pos h12 h3
            linarith
        rw [Finset.sum_neg_distrib] at hneg
        linarith
      have hpeval : (polarDeriv d g).eval r = (d : ℝ) * g.eval r - r * g.derivative.eval r := by
        simp [polarDeriv]
      rw [hpeval, hgr, mul_zero, zero_sub] at hpol_neg
      intro hd0; rw [hd0, mul_zero] at hpol_neg; linarith
    let Spos := (g.roots.filter (fun r => 0 < r)).toFinset
    have hSpos_le : Spos.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
      have hm1 := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr₁)
      have hm2 := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr₂)
      have hev1 : g.eval r₁ = 0 := (Polynomial.mem_roots hg_ne).mp hm1.1
      have hev2 : g.eval r₂ = 0 := (Polynomial.mem_roots hg_ne).mp hm2.1
      rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
      · have := hphi_mono hm1.2 hlt; rw [hev1, hev2, zero_div, zero_div] at this; exact absurd this (lt_irrefl 0)
      · exact heq
      · have := hphi_mono hm2.2 hgt; rw [hev1, hev2, zero_div, zero_div] at this; exact absurd this (lt_irrefl 0)
    calc
      (g.roots.filter (fun r => 0 < r)).card
          = ∑ r ∈ Spos, (g.roots.filter (fun r => 0 < r)).count r :=
            (Multiset.toFinset_sum_count_eq _).symm
      _ ≤ ∑ _r ∈ Spos, 1 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hm := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hr)
            rw [Multiset.count_filter_of_pos hm.2, Polynomial.count_roots]
            by_contra hgt
            have hdvd : (X - C r) ^ 2 ∣ g :=
              (Polynomial.le_rootMultiplicity_iff hg_ne).mp (by omega)
            rcases hdvd with ⟨q, hq⟩
            have hder := congrArg (fun f => f.derivative.eval r) hq
            simp [Polynomial.derivative_mul, Polynomial.derivative_pow] at hder
            exact hsimple r hm.2 ((Polynomial.mem_roots hg_ne).mp hm.1) hder
      _ = Spos.card := by simp
      _ ≤ 1 := hSpos_le

end BLS082

end
