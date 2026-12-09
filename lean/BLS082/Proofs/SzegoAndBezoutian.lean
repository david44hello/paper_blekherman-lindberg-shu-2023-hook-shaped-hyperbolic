/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import BLS082.Defs.Hyperbolic
public import BLS082.Proofs.ClassicalTools
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Szegő Composition Theorem and Hermite–Biehler Bézoutian PSD

Self-contained proofs of:
- Szegő's Composition Theorem (`szego_composition`) via the complex upper-half-plane Laguerre
  induction and Cauchy–Schwarz;
- Exact Bézoutian evaluation identity (`bezoutian_eval_eq`) and Hermite–Biehler positive
  semidefiniteness from strict interlacing (`bezoutian_posSemidef_of_interlacing`).
-/

public section

namespace BLS082

open Polynomial Filter Topology

/-! ### Section 1: Complex Half-Plane & Real Szegő Composition Theorem -/

private noncomputable def normCoeffC (m : ℕ) (f : Polynomial ℂ) (k : ℕ) : ℂ :=
  f.coeff (m - k) / (Nat.choose m k : ℂ)

private noncomputable def szegoCompC (m : ℕ) (f h : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C ((Nat.choose m k : ℂ) * normCoeffC m f k * normCoeffC m h k) *
      Polynomial.X ^ (m - k)

private noncomputable def polarDerivC (m : ℕ) (f : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (m : ℂ) * f - Polynomial.X * f.derivative

private lemma szegoCompC_map (m : ℕ) (f h : Polynomial ℝ) :
    (szegoComp m f h).map (algebraMap ℝ ℂ) =
      szegoCompC m (f.map (algebraMap ℝ ℂ)) (h.map (algebraMap ℝ ℂ)) := by
  unfold szegoComp szegoCompC normCoeff normCoeffC
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [map_div₀, map_mul, map_natCast]

private lemma choose_mul_sub_eq {m j : ℕ} (hjm : j < m) :
    (m - j) * Nat.choose m j = m * Nat.choose (m - 1) j := by
  have hsym := Nat.add_one_mul_choose_eq (m - 1) (m - 1 - j)
  have hm1 : m - 1 + 1 = m := by omega
  have hsub1 : m - 1 - (m - 1 - j) = j := by omega
  have hsub2 : m - (m - 1 - j + 1) = j := by omega
  have hsub3 : m - 1 - j + 1 = m - j := by omega
  rw [hm1] at hsym
  have hc1 : (m - 1).choose (m - 1 - j) = (m - 1).choose j := by
    rw [← Nat.choose_symm (by omega : m - 1 - j ≤ m - 1), hsub1]
  have hc2 : m.choose (m - 1 - j + 1) = m.choose j := by
    rw [← Nat.choose_symm (by omega : m - 1 - j + 1 ≤ m), hsub2]
  rw [hc1, hc2, hsub3] at hsym
  linarith

private lemma szegoCompC_mul_X_add_C_eval {m : ℕ} (hm : 1 ≤ m)
    (a : ℝ) (A1 B : Polynomial ℂ) (hA1 : A1.natDegree ≤ m - 1) (z : ℂ) :
    (szegoCompC m ((Polynomial.X + Polynomial.C (a : ℂ)) * A1) B).eval z =
      (szegoCompC (m - 1) A1
        (Polynomial.C (z / (m : ℂ)) * B.derivative +
          Polynomial.C ((a : ℂ) / (m : ℂ)) * polarDerivC m B)).eval z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (szegoCompC m ((Polynomial.X + Polynomial.C (a : ℂ)) * A1) B).eval z =
      ∑ k ∈ Finset.range (m + 1),
        (((Polynomial.X + Polynomial.C (a : ℂ)) * A1).coeff (m - k)) *
          normCoeffC m B k * z ^ (m - k) := by
    unfold szegoCompC
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (Nat.choose m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    unfold normCoeffC
    rw [mul_div_cancel₀ _ hch]
  have h2 : (szegoCompC (m - 1) A1
        (Polynomial.C (z / (m : ℂ)) * B.derivative +
          Polynomial.C ((a : ℂ) / (m : ℂ)) * polarDerivC m B)).eval z =
      ∑ j ∈ Finset.range m,
        A1.coeff (m - 1 - j) *
          (z * normCoeffC m B j + (a : ℂ) * normCoeffC m B (j + 1)) * z ^ (m - 1 - j) := by
    unfold szegoCompC
    rw [show m - 1 + 1 = m by omega, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hch1 : ((Nat.choose (m - 1) j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch2 : ((Nat.choose m j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hch3 : ((Nat.choose m (j + 1) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hncA : (Nat.choose (m - 1) j : ℂ) * normCoeffC (m - 1) A1 j = A1.coeff (m - 1 - j) := by
      unfold normCoeffC; exact mul_div_cancel₀ _ hch1
    rw [hncA]
    have hnc : normCoeffC (m - 1)
        (Polynomial.C (z / (m : ℂ)) * B.derivative +
          Polynomial.C ((a : ℂ) / (m : ℂ)) * polarDerivC m B) j =
        z * normCoeffC m B j + (a : ℂ) * normCoeffC m B (j + 1) := by
      unfold normCoeffC polarDerivC
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_derivative, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hsub1 : m - 1 - j + 1 = m - j := by omega
      have hsub2 : m - 1 - j = m - (j + 1) := by omega
      have hXmul : (Polynomial.X * B.derivative).coeff (m - 1 - j) =
          ((m - 1 - j : ℕ) : ℂ) * B.coeff (m - 1 - j) := by
        rcases h : m - 1 - j with _ | r
        · simp
        · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
      rw [hXmul, hsub1, hsub2]
      have hid1 : ((m - j : ℕ) : ℂ) * (Nat.choose m j : ℂ) =
          (m : ℂ) * (Nat.choose (m - 1) j : ℂ) := by
        exact_mod_cast choose_mul_sub_eq hjm
      have hid2 : ((j + 1 : ℕ) : ℂ) * (Nat.choose m (j + 1) : ℂ) =
          (m : ℂ) * (Nat.choose (m - 1) j : ℂ) := by
        have hnat := Nat.add_one_mul_choose_eq (m - 1) j
        rw [show m - 1 + 1 = m by omega, mul_comm (m.choose (j + 1))] at hnat
        exact_mod_cast hnat.symm
      have hsub_cast : (m : ℂ) - ((m - (j + 1) : ℕ) : ℂ) = ((j + 1 : ℕ) : ℂ) := by
        have : ((m - (j + 1) : ℕ) : ℂ) = (m : ℂ) - ((j + 1 : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega : j + 1 ≤ m)]
        rw [this]; ring
      have hsub_cast2 : ((m - (j + 1) : ℕ) : ℂ) + 1 = ((m - j : ℕ) : ℂ) := by
        have : m - (j + 1) + 1 = m - j := by omega
        exact_mod_cast this
      have hsub_r : (m : ℂ) * B.coeff (m - (j + 1)) -
          ((m - (j + 1) : ℕ) : ℂ) * B.coeff (m - (j + 1)) =
          ((j + 1 : ℕ) : ℂ) * B.coeff (m - (j + 1)) := by
        rw [← sub_mul, hsub_cast]
      rw [hsub_r, hsub_cast2]
      field_simp [hm0, hch1, hch2, hch3]
      have hcore :
          (z * B.coeff (m - j) * ((m - j : ℕ) : ℂ) +
              (a : ℂ) * ((j + 1 : ℕ) : ℂ) * B.coeff (m - (j + 1))) *
              (Nat.choose m j : ℂ) * (Nat.choose m (j + 1) : ℂ) =
          (m : ℂ) * (Nat.choose (m - 1) j : ℂ) *
            (z * B.coeff (m - j) * (Nat.choose m (j + 1) : ℂ) +
              (a : ℂ) * B.coeff (m - (j + 1)) * (Nat.choose m j : ℂ)) := by
        calc
          (z * B.coeff (m - j) * ((m - j : ℕ) : ℂ) +
              (a : ℂ) * ((j + 1 : ℕ) : ℂ) * B.coeff (m - (j + 1))) *
              (Nat.choose m j : ℂ) * (Nat.choose m (j + 1) : ℂ)
              = z * B.coeff (m - j) * (((m - j : ℕ) : ℂ) * (Nat.choose m j : ℂ)) *
                  (Nat.choose m (j + 1) : ℂ) +
                (a : ℂ) * B.coeff (m - (j + 1)) *
                  (((j + 1 : ℕ) : ℂ) * (Nat.choose m (j + 1) : ℂ)) * (Nat.choose m j : ℂ) := by ring
          _ = (m : ℂ) * (Nat.choose (m - 1) j : ℂ) *
              (z * B.coeff (m - j) * (Nat.choose m (j + 1) : ℂ) +
                (a : ℂ) * B.coeff (m - (j + 1)) * (Nat.choose m j : ℂ)) := by
                rw [hid1, hid2]; ring
      linear_combination hcore
    rw [hnc]
  rw [h1, h2]
  have hrhs_split :
      ∑ j ∈ Finset.range m,
        A1.coeff (m - 1 - j) *
          (z * normCoeffC m B j + (a : ℂ) * normCoeffC m B (j + 1)) * z ^ (m - 1 - j) =
      (∑ j ∈ Finset.range m, A1.coeff (m - 1 - j) * normCoeffC m B j * z ^ (m - j)) +
      (∑ j ∈ Finset.range m, (a : ℂ) * A1.coeff (m - 1 - j) * normCoeffC m B (j + 1) * z ^ (m - (j + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hpow1 : z * z ^ (m - 1 - j) = z ^ (m - j) := by
      rw [← pow_succ', show m - 1 - j + 1 = m - j by omega]
    have hsub2 : m - 1 - j = m - (j + 1) := by omega
    calc
      A1.coeff (m - 1 - j) * (z * normCoeffC m B j + (a : ℂ) * normCoeffC m B (j + 1)) * z ^ (m - 1 - j)
          = A1.coeff (m - 1 - j) * normCoeffC m B j * (z * z ^ (m - 1 - j)) +
            (a : ℂ) * A1.coeff (m - 1 - j) * normCoeffC m B (j + 1) * z ^ (m - 1 - j) := by ring
      _ = A1.coeff (m - 1 - j) * normCoeffC m B j * z ^ (m - j) +
            (a : ℂ) * A1.coeff (m - 1 - j) * normCoeffC m B (j + 1) * z ^ (m - (j + 1)) := by
            rw [hpow1, hsub2]
  rw [hrhs_split]
  have hlhs_split :
      ∑ k ∈ Finset.range (m + 1),
        (((Polynomial.X + Polynomial.C (a : ℂ)) * A1).coeff (m - k)) *
          normCoeffC m B k * z ^ (m - k) =
      (∑ k ∈ Finset.range (m + 1), (Polynomial.X * A1).coeff (m - k) * normCoeffC m B k * z ^ (m - k)) +
      (∑ k ∈ Finset.range (m + 1), (a : ℂ) * A1.coeff (m - k) * normCoeffC m B k * z ^ (m - k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    ring
  rw [hlhs_split]
  congr 1
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [show m - j = (m - 1 - j) + 1 by omega, Polynomial.coeff_X_mul]
  · rw [Finset.sum_range_succ']
    have hfirst : A1.coeff (m - 0) = 0 := by
      rw [Nat.sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hfirst, mul_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show m - (j + 1) = m - 1 - j by omega]

private lemma szego_complex_uhp :
    ∀ (m : ℕ) (A : Polynomial ℝ) (B : Polynomial ℂ),
      A ≠ 0 → A.natDegree = m → IsRealRooted A → (∀ r ∈ A.roots, r < 0) →
      B.natDegree ≤ m → (∀ w : ℂ, 0 < w.im → B.eval w ≠ 0) →
      ∀ z : ℂ, 0 < z.im → (szegoCompC m (A.map (algebraMap ℝ ℂ)) B).eval z ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro A B hAne hAdeg _ _ hBdeg hBuhp z _
    have hA0 : A.coeff 0 ≠ 0 := by
      intro h0
      apply hAne; ext k; rcases k with _ | k
      · exact h0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hB0 : B.coeff 0 ≠ 0 := by
      intro h0
      have hBzero : B = 0 := by
        ext k; rcases k with _ | k
        · exact h0
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact hBuhp Complex.I (by simp) (by simp [hBzero])
    unfold szegoCompC normCoeffC
    simp [hA0, hB0]
  | succ m ih =>
    intro A B hAne hAdeg hAreal hAneg hBdeg hBuhp z hzim
    have hcard : A.roots.card = m + 1 := by rw [isRealRooted_iff_card_roots.mp hAreal, hAdeg]
    have hrne : A.roots ≠ 0 := by intro h0; rw [h0] at hcard; simp at hcard
    obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hrne
    have hr₀_neg : r₀ < 0 := hAneg r₀ hr₀
    set a : ℝ := -r₀
    have ha_pos : 0 < a := by linarith
    have hdvd : (Polynomial.X + Polynomial.C a) ∣ A := by
      have hroot : A.IsRoot r₀ := (Polynomial.mem_roots hAne).mp hr₀
      have hsub : Polynomial.X - Polynomial.C r₀ = Polynomial.X + Polynomial.C a := by
        simp [a, sub_eq_add_neg]
      rw [← hsub]; exact Polynomial.dvd_iff_isRoot.mpr hroot
    rcases hdvd with ⟨A1, hAeq⟩
    have hA1_ne : A1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hAeq; exact hAne hAeq
    have hXadd_ne : (Polynomial.X + Polynomial.C a : Polynomial ℝ) ≠ 0 := by
      intro h0; have := congrArg (fun p => p.coeff 1) h0; simp at this
    have hA1_deg : A1.natDegree = m := by
      have hmul := Polynomial.natDegree_mul hXadd_ne hA1_ne
      rw [← hAeq, hAdeg, Polynomial.natDegree_X_add_C] at hmul; omega
    have hA1_real : IsRealRooted A1 := isRealRooted_of_dvd hAne ⟨_, by rw [mul_comm]; exact hAeq⟩ hAreal
    have hA1_neg : ∀ r ∈ A1.roots, r < 0 := by
      intro r hr
      apply hAneg
      rw [hAeq, Polynomial.roots_mul (mul_ne_zero hXadd_ne hA1_ne)]
      exact Multiset.mem_add.mpr (Or.inr hr)
    have hmap_eq : A.map (algebraMap ℝ ℂ) =
        (Polynomial.X + Polynomial.C (a : ℂ)) * A1.map (algebraMap ℝ ℂ) := by
      rw [hAeq, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [hmap_eq, szegoCompC_mul_X_add_C_eval (by omega) a _ B
      (by rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hA1_deg]; omega) z]
    set m1 : ℕ := m + 1
    set Cpoly : Polynomial ℂ :=
      Polynomial.C (z / (m1 : ℂ)) * B.derivative +
        Polynomial.C ((a : ℂ) / (m1 : ℂ)) * polarDerivC m1 B
    have hC_deg : Cpoly.natDegree ≤ m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      simp only [Cpoly, polarDerivC, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_derivative]
      have hXmul : (Polynomial.X * B.derivative).coeff k = (k : ℂ) * B.coeff k := by
        rcases k with _ | r
        · simp
        · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
      rw [hXmul]
      by_cases hkm1 : k = m1
      · subst hkm1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBdeg (by omega))]; ring
      · have hgt : m1 < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBdeg hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hBdeg (by omega))]; ring
    have hC_uhp : ∀ w : ℂ, 0 < w.im → Cpoly.eval w ≠ 0 := by
      intro w hwim hCw
      have hm1_ne : (m1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hBw_ne : B.eval w ≠ 0 := hBuhp w hwim
      have hB_ne : B ≠ 0 := by intro h0; rw [h0] at hBw_ne; simp at hBw_ne
      have hBsplits : B.Splits := IsAlgClosed.splits B
      have hBfac := Polynomial.Splits.eq_prod_roots hBsplits
      have hBcard : B.roots.card = B.natDegree := Polynomial.splits_iff_card_roots.mp hBsplits
      have hCw_eq : (a : ℂ) * B.eval w + ((z - (a : ℂ) * w) / (m1 : ℂ)) * B.derivative.eval w = 0 := by
        have h1 : Cpoly.eval w =
            (z / (m1 : ℂ)) * B.derivative.eval w +
              ((a : ℂ) / (m1 : ℂ)) * ((m1 : ℂ) * B.eval w - w * B.derivative.eval w) := by
          simp [Cpoly, polarDerivC]
        rw [h1] at hCw
        have h2 : (z / (m1 : ℂ)) * B.derivative.eval w +
              ((a : ℂ) / (m1 : ℂ)) * ((m1 : ℂ) * B.eval w - w * B.derivative.eval w) =
            (a : ℂ) * B.eval w + ((z - (a : ℂ) * w) / (m1 : ℂ)) * B.derivative.eval w := by
          field_simp [hm1_ne]; ring
        rw [← h2]; exact hCw
      have hlogderiv : B.derivative.eval w / B.eval w = (B.roots.map (fun b => (w - b)⁻¹)).sum := by
        have haux : ∀ (s : Multiset ℂ), (∀ b ∈ s, w - b ≠ 0) →
            (s.map (fun b => Polynomial.X - Polynomial.C b)).prod.derivative.eval w /
              (s.map (fun b => Polynomial.X - Polynomial.C b)).prod.eval w =
            (s.map (fun b => (w - b)⁻¹)).sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons b s ihs =>
            intro hne
            have hwb : w - b ≠ 0 := hne b (Multiset.mem_cons_self b s)
            have hsne : ∀ b' ∈ s, w - b' ≠ 0 := fun b' hb' => hne b' (Multiset.mem_cons_of_mem hb')
            have hprod_ne : (s.map (fun b' => Polynomial.X - Polynomial.C b')).prod.eval w ≠ 0 := by
              rw [Polynomial.eval_multiset_prod]
              intro h0
              rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0) with ⟨q, hq, hq0⟩
              rcases Multiset.mem_map.mp hq with ⟨b', hb', rfl⟩
              simp at hq0
              exact hsne b' hb' hq0
            simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
              Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
              Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
              Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            rw [add_div, div_mul_cancel_right₀ hprod_ne, mul_div_mul_left _ _ hwb, ihs hsne]
        have hroot_ne : ∀ b ∈ B.roots, w - b ≠ 0 := fun b hb h0 => by
          have hwb : w = b := sub_eq_zero.mp h0
          rw [hwb] at hBw_ne
          exact hBw_ne ((Polynomial.mem_roots hB_ne).mp hb)
        have hlc_ne : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB_ne
        conv_lhs => rw [hBfac]
        simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.eval_mul, Polynomial.eval_C]
        rw [mul_div_mul_left _ _ hlc_ne]
        exact haux B.roots hroot_ne
      have hb_im : ∀ b ∈ B.roots, b.im ≤ 0 := fun b hb => by
        by_contra hgt; exact hBuhp b (not_le.mp hgt) ((Polynomial.mem_roots hB_ne).mp hb)
      set M : ℂ := ((m1 : ℂ)⁻¹) * (B.roots.map (fun b => (w - b)⁻¹)).sum
      have hM_eq : (a : ℂ) + (z - (a : ℂ) * w) * M = 0 := by
        have hdiv := congrArg (fun x => x / B.eval w) hCw_eq
        simp only [zero_div, add_div, mul_div_cancel_right₀ _ hBw_ne, mul_div_assoc] at hdiv
        rw [hlogderiv] at hdiv
        have : ((z - (a : ℂ) * w) / (m1 : ℂ)) * (B.roots.map (fun b => (w - b)⁻¹)).sum =
            (z - (a : ℂ) * w) * M := by simp only [M, div_eq_mul_inv]; ring
        rw [this] at hdiv; exact hdiv
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      have hM_ne : M ≠ 0 := by intro h0; rw [h0, mul_zero, add_zero] at hM_eq; exact haC hM_eq
      have hMinv : w - z / (a : ℂ) = M⁻¹ := by
        have h1 : (a : ℂ) * w - z = (a : ℂ) * M⁻¹ := by
          apply mul_right_cancel₀ hM_ne
          rw [mul_assoc, inv_mul_cancel₀ hM_ne, mul_one]
          linear_combination -hM_eq
        calc w - z / (a : ℂ) = ((a : ℂ) * w - z) / (a : ℂ) := by field_simp [haC]
          _ = ((a : ℂ) * M⁻¹) / (a : ℂ) := by rw [h1]
          _ = M⁻¹ := mul_div_cancel_left₀ _ haC
      set l := B.roots.toList
      have hl_len : l.length ≤ m1 := by simp [l, hBcard]; exact hBdeg
      have hM_sum : M = ((m1 : ℂ)⁻¹) * ∑ i : Fin l.length, (w - l.get i)⁻¹ := by
        simp only [M]; congr 1
        have hlist_sum : ∀ (xs : List ℂ), xs.sum = ∑ i : Fin xs.length, xs.get i := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            rw [List.sum_cons, ih]
            exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => (x :: xs).get i)).symm
        rw [← Multiset.coe_toList B.roots, Multiset.map_coe, Multiset.sum_coe, hlist_sum]
        refine Finset.sum_bij (fun i _ => ⟨i.val, by simpa [l] using i.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by simpa [l] using j.isLt⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp [l])
      have hM_im : -M.im = (m1 : ℝ)⁻¹ * ∑ i : Fin l.length,
          (w.im - (l.get i).im) / Complex.normSq (w - l.get i) := by
        rw [hM_sum]
        have hinv_cast : ((m1 : ℂ)⁻¹) = (((m1 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
        rw [hinv_cast]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.im_sum, Complex.inv_im, Complex.sub_im, neg_div]
        rw [← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      have hCS : w.im * Complex.normSq M ≤ -M.im := by
        let u : Fin l.length → ℂ := fun i => (w - l.get i)⁻¹
        have hns_sum : Complex.normSq (∑ i : Fin l.length, u i) ≤
            (l.length : ℝ) * ∑ i : Fin l.length, Complex.normSq (u i) := by
          have hre_cs : (∑ i : Fin l.length, (u i).re) ^ 2 ≤
              (l.length : ℝ) * ∑ i : Fin l.length, (u i).re ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l.length)))
              (f := fun i => (u i).re)
          have him_cs : (∑ i : Fin l.length, (u i).im) ^ 2 ≤
              (l.length : ℝ) * ∑ i : Fin l.length, (u i).im ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin l.length)))
              (f := fun i => (u i).im)
          rw [Complex.normSq_apply]
          simp only [Complex.re_sum, Complex.im_sum, ← sq]
          calc
            (∑ i, (u i).re) ^ 2 + (∑ i, (u i).im) ^ 2
                ≤ (l.length : ℝ) * ∑ i, (u i).re ^ 2 + (l.length : ℝ) * ∑ i, (u i).im ^ 2 :=
                  add_le_add hre_cs him_cs
            _ = (l.length : ℝ) * ∑ i, Complex.normSq (u i) := by
                  rw [← mul_add, ← Finset.sum_add_distrib]
                  congr 1; refine Finset.sum_congr rfl fun i _ => by
                    rw [Complex.normSq_apply, sq, sq]
        have hm1_pos : (0 : ℝ) < (m1 : ℝ) := Nat.cast_pos.mpr (by omega)
        have hns_M : Complex.normSq M = ((m1 : ℝ) ^ 2)⁻¹ * Complex.normSq (∑ i : Fin l.length, u i) := by
          rw [hM_sum, map_mul, map_inv₀, Complex.normSq_natCast, sq]
        rw [hns_M, hM_im]
        have hl_le_R : (l.length : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hl_len
        have hstep1 : w.im * (((m1 : ℝ) ^ 2)⁻¹ * Complex.normSq (∑ i : Fin l.length, u i)) ≤
            w.im * (((m1 : ℝ) ^ 2)⁻¹ * ((m1 : ℝ) * ∑ i : Fin l.length, Complex.normSq (u i))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hwim.le
          exact le_trans hns_sum (mul_le_mul_of_nonneg_right hl_le_R
            (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _))
        have hstep2 : w.im * (((m1 : ℝ) ^ 2)⁻¹ * ((m1 : ℝ) * ∑ i : Fin l.length, Complex.normSq (u i))) =
            (m1 : ℝ)⁻¹ * ∑ i : Fin l.length, w.im / Complex.normSq (w - l.get i) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [u, map_inv₀]
          field_simp [hm1_pos.ne']
        have hstep3 : (m1 : ℝ)⁻¹ * ∑ i : Fin l.length, w.im / Complex.normSq (w - l.get i) ≤
            (m1 : ℝ)⁻¹ * ∑ i : Fin l.length, (w.im - (l.get i).im) / Complex.normSq (w - l.get i) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
          refine div_le_div_of_nonneg_right ?_ (Complex.normSq_nonneg _)
          have hmem : l.get i ∈ B.roots := Multiset.mem_toList.mp (List.get_mem l i)
          linarith [hb_im _ hmem]
        exact le_trans hstep1 (by rw [hstep2]; exact hstep3)
      have hMinv_im := congrArg Complex.im hMinv
      have hlhs_im : (w - z / (a : ℂ)).im = w.im - z.im / a := by
        rw [Complex.sub_im, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
      have hrhs_im : (M⁻¹).im = -M.im / Complex.normSq M := by rw [Complex.inv_im, neg_div]
      rw [hlhs_im, hrhs_im] at hMinv_im
      have hge : w.im ≤ -M.im / Complex.normSq M := (le_div_iff₀ (Complex.normSq_pos.mpr hM_ne)).mpr hCS
      have hpos_za : 0 < z.im / a := div_pos hzim ha_pos
      linarith
    exact ih A1 Cpoly hA1_ne hA1_deg hA1_real hA1_neg hC_deg hC_uhp z hzim

/-- Szegő's Composition Theorem: if `A, B ∈ ℝ[t]_m` are real-rooted and all roots of `A` lie on
one closed half-line (`≥ 0` or `≤ 0`), then `szegoComp m A B` is real-rooted. -/
theorem szego_composition {m : ℕ} {A B : Polynomial ℝ}
    (hAdeg : A.natDegree ≤ m) (hBdeg : B.natDegree ≤ m)
    (hAR : IsRealRooted A) (hBR : IsRealRooted B)
    (hAsign : (∀ r ∈ A.roots, 0 ≤ r) ∨ (∀ r ∈ A.roots, r ≤ 0)) :
    IsRealRooted (szegoComp m A B) := by
  by_cases hA0 : A = 0
  · subst hA0
    have : szegoComp m 0 B = 0 := by unfold szegoComp normCoeff; simp
    rw [this]; exact isRealRooted_zero
  by_cases hB0 : B = 0
  · subst hB0
    have : szegoComp m A 0 = 0 := by unfold szegoComp normCoeff; simp
    rw [this]; exact isRealRooted_zero
  have hnonpos : ∀ (A' B' : Polynomial ℝ), A' ≠ 0 → B' ≠ 0 →
      A'.natDegree ≤ m → B'.natDegree ≤ m → IsRealRooted A' → IsRealRooted B' →
      (∀ r ∈ A'.roots, r ≤ 0) → IsRealRooted (szegoComp m A' B') := by
    intro A' B' hA'ne hB'ne hA'deg hB'deg hA'R hB'R hA'le
    let eps : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
    have heps_pos : ∀ k, 0 < eps k := fun k => inv_pos.mpr (by positivity)
    let Ak : ℕ → Polynomial ℝ := fun k =>
      (C (eps k) * X + 1) ^ (m - A'.natDegree) * A'.comp (X + C (eps k))
    have hAk_real : ∀ k, IsRealRooted (szegoComp m (Ak k) B') := by
      intro k
      have hlin_deg : (C (eps k) * X + 1 : Polynomial ℝ).natDegree = 1 := by
        have h1 : (C (eps k) * X : Polynomial ℝ).natDegree = 1 := by
          rw [Polynomial.natDegree_C_mul (heps_pos k).ne', Polynomial.natDegree_X]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; simp), h1]
      have hlin_ne : (C (eps k) * X + 1 : Polynomial ℝ) ≠ 0 := by
        intro h0; rw [h0] at hlin_deg; simp at hlin_deg
      have hcomp_ne : A'.comp (X + C (eps k)) ≠ 0 := by
        intro h0
        have h1 := congrArg (fun p => p.comp (X - C (eps k))) h0
        rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
          sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at h1
        exact hA'ne h1
      have hAk_ne : Ak k ≠ 0 := mul_ne_zero (pow_ne_zero _ hlin_ne) hcomp_ne
      have hAk_deg : (Ak k).natDegree = m := by
        rw [Polynomial.natDegree_mul (pow_ne_zero _ hlin_ne) hcomp_ne,
          Polynomial.natDegree_pow, hlin_deg, mul_one,
          Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        omega
      have hAk_R : IsRealRooted (Ak k) := by
        refine isRealRooted_mul (isRealRooted_pow ?_ _) ?_
        · have : C (eps k) * X + 1 = C (eps k) * X - C (-1) := by simp [sub_neg_eq_add]
          rw [this]; exact isRealRooted_C_mul_X_sub_C _ _
        · have : X + C (eps k) = C 1 * X + C (eps k) := by simp
          rw [this]; exact (isRealRooted_comp_linear one_ne_zero).mpr hA'R
      have hAk_neg : ∀ r ∈ (Ak k).roots, r < 0 := by
        intro r hr
        have hroot : (Ak k).eval r = 0 := (Polynomial.mem_roots hAk_ne).mp hr
        simp only [Ak, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp,
          mul_eq_zero, pow_eq_zero_iff'] at hroot
        rcases hroot with ⟨hlin, _⟩ | hcomp
        · have : r = -(eps k)⁻¹ := by
            have := heps_pos k; field_simp [this.ne'] at hlin ⊢; linarith
          rw [this]; exact neg_lt_zero.mpr (inv_pos.mpr (heps_pos k))
        · have hmem : r + eps k ∈ A'.roots := (Polynomial.mem_roots hA'ne).mpr hcomp
          linarith [hA'le _ hmem, heps_pos k]
      by_cases hsz0 : szegoComp m (Ak k) B' = 0
      · rw [hsz0]; exact isRealRooted_zero
      rw [isRealRooted_iff_complex_roots_real hsz0]
      intro z hz
      have hBuhp : ∀ w : ℂ, 0 < w.im → (B'.map (algebraMap ℝ ℂ)).eval w ≠ 0 := fun w hwim h0 => by
        have haev : Polynomial.aeval w B' = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact h0
        linarith [(isRealRooted_iff_complex_roots_real hB'ne).mp hB'R w haev]
      have hmap_sz := szegoCompC_map m (Ak k) B'
      have hz' : (szegoCompC m ((Ak k).map (algebraMap ℝ ℂ)) (B'.map (algebraMap ℝ ℂ))).eval z = 0 := by
        rw [← hmap_sz]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hz
        exact hz
      by_contra hzim
      rcases lt_or_gt_of_ne hzim with hneg | hpos
      · have hconj_root : (szegoCompC m ((Ak k).map (algebraMap ℝ ℂ))
            (B'.map (algebraMap ℝ ℂ))).eval (starRingEnd ℂ z) = 0 := by
          rw [← hmap_sz]
          have hconj := congrArg (starRingEnd ℂ) hz
          simp only [map_zero] at hconj
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hconj
          have hfix : Polynomial.eval (starRingEnd ℂ z) ((szegoComp m (Ak k) B').map (algebraMap ℝ ℂ)) =
              starRingEnd ℂ (Polynomial.eval z ((szegoComp m (Ak k) B').map (algebraMap ℝ ℂ))) := by
            rw [Polynomial.eval_map, Polynomial.eval_map]
            have hhom := Polynomial.hom_eval₂ (szegoComp m (Ak k) B') (algebraMap ℝ ℂ) (starRingEnd ℂ) z
            have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext x; simp
            rw [hcomp] at hhom
            exact hhom.symm
          rw [hfix]; exact hconj
        exact szego_complex_uhp m (Ak k) (B'.map (algebraMap ℝ ℂ)) hAk_ne hAk_deg hAk_R hAk_neg
          (by rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective])
          hBuhp (starRingEnd ℂ z) (by simp; linarith) hconj_root
      · exact szego_complex_uhp m (Ak k) (B'.map (algebraMap ℝ ℂ)) hAk_ne hAk_deg hAk_R hAk_neg
          (by rwa [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective])
          hBuhp z hpos hz'
    have hsz_deg : ∀ f : Polynomial ℝ, (szegoComp m f B').natDegree ≤ m := fun f => by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      unfold szegoComp; rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right (by omega)
    have heps_lim : Tendsto eps atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hAk_lim : ∀ j, Tendsto (fun k => (Ak k).coeff j) atTop (𝓝 (A'.coeff j)) := by
      have hpow_lim : ∀ (r j : ℕ),
          Tendsto (fun k => ((C (eps k) * X + 1 : Polynomial ℝ) ^ r).coeff j) atTop
            (𝓝 ((1 : Polynomial ℝ).coeff j)) := by
        intro r
        induction r with
        | zero => intro j; simp
        | succ r ihr =>
          intro j
          simp_rw [pow_succ, Polynomial.coeff_mul]
          have h1 : ((1 : Polynomial ℝ)).coeff j =
              ∑ pq ∈ Finset.antidiagonal j, (1 : Polynomial ℝ).coeff pq.1 * (1 : Polynomial ℝ).coeff pq.2 := by
            simpa using (Polynomial.coeff_mul (1 : Polynomial ℝ) 1 j)
          rw [h1]
          refine tendsto_finsetSum _ fun pq _ => (ihr pq.1).mul ?_
          rcases pq.2 with _ | _ | n
          · simp
          · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_one,
              show ((1 : ℕ) = 0) = False by decide, ↓reduceIte, add_zero]
            exact heps_lim
          · simp
      have hcomp_lim : ∀ (P : Polynomial ℝ) (j : ℕ),
          Tendsto (fun k => (P.comp (X + C (eps k))).coeff j) atTop (𝓝 (P.coeff j)) := by
        intro P
        induction P using Polynomial.induction_on' with
        | add p q ihp ihq =>
          intro j; simp_rw [Polynomial.add_comp, Polynomial.coeff_add]; exact (ihp j).add (ihq j)
        | monomial n c =>
          intro j
          simp_rw [Polynomial.monomial_comp, Polynomial.coeff_C_mul]
          have hXpow : ∀ (r j : ℕ),
              Tendsto (fun k => ((X + C (eps k) : Polynomial ℝ) ^ r).coeff j) atTop
                (𝓝 ((X ^ r : Polynomial ℝ).coeff j)) := by
            intro r
            induction r with
            | zero => intro j; simp
            | succ r ihr =>
              intro j
              simp_rw [pow_succ, Polynomial.coeff_mul]
              refine tendsto_finsetSum _ fun pq _ => (ihr pq.1).mul ?_
              rcases pq.2 with _ | _ | t
              · simpa using heps_lim
              · simp
              · simp
          have hmon : (Polynomial.monomial n c).coeff j = c * (X ^ n : Polynomial ℝ).coeff j := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_C_mul]
          rw [hmon]
          exact (hXpow n j).const_mul c
      intro j
      simp_rw [Ak, Polynomial.coeff_mul]
      have h1 : A'.coeff j = ∑ pq ∈ Finset.antidiagonal j,
          (1 : Polynomial ℝ).coeff pq.1 * A'.coeff pq.2 := by
        simpa using (Polynomial.coeff_mul (1 : Polynomial ℝ) A' j)
      rw [h1]
      refine tendsto_finsetSum _ fun pq _ => (hpow_lim (m - A'.natDegree) pq.1).mul (hcomp_lim A' pq.2)
    refine hurwitz_real_rooted_limit (fun k => hsz_deg (Ak k)) (hsz_deg A') hAk_real ?_
    intro j hj
    have hcoeff : ∀ f : Polynomial ℝ, (szegoComp m f B').coeff j =
        (Nat.choose m (m - j) : ℝ) * normCoeff m f (m - j) * normCoeff m B' (m - j) := fun f => by
      unfold szegoComp; rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (m - j)]
      · rw [ite_eq_left (by omega)]
      · intro k hk hne; rw [ite_eq_right]; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    simp_rw [hcoeff, normCoeff, Nat.sub_sub_self hj]
    exact (((hAk_lim j).div_const _).const_mul _).mul_const _
  rcases hAsign with hpos | hneg
  · let Aneg := A.comp (-X)
    let Bneg := B.comp (-X)
    have hAneg_ne : Aneg ≠ 0 := by
      intro h0; have := congrArg (fun p => p.comp (-X)) h0
      rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
        Polynomial.comp_X, Polynomial.zero_comp] at this; exact hA0 this
    have hBneg_ne : Bneg ≠ 0 := by
      intro h0; have := congrArg (fun p => p.comp (-X)) h0
      rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
        Polynomial.comp_X, Polynomial.zero_comp] at this; exact hB0 this
    have hAneg_deg : Aneg.natDegree ≤ m := by simpa [Aneg, Polynomial.natDegree_comp] using hAdeg
    have hBneg_deg : Bneg.natDegree ≤ m := by simpa [Bneg, Polynomial.natDegree_comp] using hBdeg
    have hAneg_R : IsRealRooted Aneg := by
      have hlin : (-X : Polynomial ℝ) = C (-1 : ℝ) * X + C 0 := by simp
      have hAeq : Aneg = A.comp (C (-1 : ℝ) * X + C 0) := by rw [← hlin]
      rw [hAeq]
      exact (isRealRooted_comp_linear (by norm_num)).mpr hAR
    have hBneg_R : IsRealRooted Bneg := by
      have hlin : (-X : Polynomial ℝ) = C (-1 : ℝ) * X + C 0 := by simp
      have hBeq : Bneg = B.comp (C (-1 : ℝ) * X + C 0) := by rw [← hlin]
      rw [hBeq]
      exact (isRealRooted_comp_linear (by norm_num)).mpr hBR
    have hAneg_le : ∀ r ∈ Aneg.roots, r ≤ 0 := fun r hr => by
      have h0 : A.eval (-r) = 0 := by
        simpa [Aneg, Polynomial.eval_comp] using (Polynomial.mem_roots hAneg_ne).mp hr
      linarith [hpos (-r) ((Polynomial.mem_roots hA0).mpr h0)]
    have hsz_neg := hnonpos Aneg Bneg hAneg_ne hBneg_ne hAneg_deg hBneg_deg hAneg_R hBneg_R hAneg_le
    have hcomp_neg_coeff : ∀ (P : Polynomial ℝ) (j : ℕ),
        (P.comp (-X)).coeff j = (-1 : ℝ) ^ j * P.coeff j := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq =>
        intro j; rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp j, ihq j]; ring
      | monomial n c =>
        intro j
        have hneg : (-X : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
          rw [neg_eq_neg_one_mul, mul_pow]; simp
        rw [Polynomial.monomial_comp, hneg, ← mul_assoc, ← map_mul,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
        by_cases h : j = n
        · subst h; simp [mul_comm]
        · have h1 : ¬ (j = n) := h
          have h2 : ¬ (n = j) := Ne.symm h
          simp [h1, h2]
    have hsz_eq : szegoComp m Aneg Bneg = szegoComp m A B := by
      unfold szegoComp normCoeff
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcomp_neg_coeff A (m - k), hcomp_neg_coeff B (m - k)]
      have hsq : (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ (m - k) = 1 := by rw [← mul_pow]; norm_num
      congr 2
      calc
        (Nat.choose m k : ℝ) * ((-1 : ℝ) ^ (m - k) * A.coeff (m - k) / (Nat.choose m k : ℝ)) *
            ((-1 : ℝ) ^ (m - k) * B.coeff (m - k) / (Nat.choose m k : ℝ))
            = (Nat.choose m k : ℝ) * (A.coeff (m - k) / (Nat.choose m k : ℝ)) *
                (B.coeff (m - k) / (Nat.choose m k : ℝ)) *
                ((-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ (m - k)) := by ring
        _ = (Nat.choose m k : ℝ) * (A.coeff (m - k) / (Nat.choose m k : ℝ)) *
              (B.coeff (m - k) / (Nat.choose m k : ℝ)) := by rw [hsq, mul_one]
    rwa [hsz_eq] at hsz_neg
  · exact hnonpos A B hA0 hB0 hAdeg hBdeg hAR hBR hneg

/-! ### Section 2: Bézoutian Identity & Hermite–Biehler Positive Semidefiniteness -/

lemma bezoutian_eval_eq {m : ℕ} {A B : Polynomial ℝ}
    (hA : A.natDegree ≤ m) (hB : B.natDegree ≤ m) (s t : ℝ) :
    (s - t) *
      (∑ i : Fin m, ∑ j : Fin m, bezoutianMatrix m A B i j * s ^ i.val * t ^ j.val) =
    A.eval s * B.eval t - A.eval t * B.eval s := by
  let c : ℕ → ℕ → ℝ := fun u v => A.coeff u * B.coeff v - A.coeff v * B.coeff u
  have hcoeff_match : ∀ (f : Fin m → Fin m → ℝ),
      (s - t) * (∑ i : Fin m, ∑ j : Fin m, f i j * s ^ i.val * t ^ j.val) =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
        ((if hp : 1 ≤ p ∧ p ≤ m ∧ q < m then f ⟨p - 1, by omega⟩ ⟨q, hp.2.2⟩ else 0) -
         (if hq : p < m ∧ 1 ≤ q ∧ q ≤ m then f ⟨p, hq.1⟩ ⟨q - 1, by omega⟩ else 0)) *
          s ^ p * t ^ q := by
    intro f
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ i : Fin m, s * ∑ j : Fin m, f i j * s ^ i.val * t ^ j.val =
        ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
          (if hp : 1 ≤ p ∧ p ≤ m ∧ q < m then f ⟨p - 1, by omega⟩ ⟨q, hp.2.2⟩ else 0) * s ^ p * t ^ q := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le_of_lt Nat.zero_lt_one, false_and, ↓reduceDIte, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, and_false, ↓reduceDIte, zero_mul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left ⟨by omega, by omega, j.isLt⟩]
      simp only [Nat.add_sub_cancel, Fin.eta]
      rw [pow_succ]; ring
    have h2 : ∑ i : Fin m, t * ∑ j : Fin m, f i j * s ^ i.val * t ^ j.val =
        ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
          (if hq : p < m ∧ 1 ≤ q ∧ q ≤ m then f ⟨p, hq.1⟩ ⟨q - 1, by omega⟩ else 0) * s ^ p * t ^ q := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, false_and, ↓reduceDIte, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le_of_lt Nat.zero_lt_one, false_and, and_false, ↓reduceDIte, zero_mul, add_zero]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left ⟨i.isLt, by omega, by omega⟩]
      simp only [Nat.add_sub_cancel, Fin.eta]
      rw [pow_succ]; ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hterm : ∀ p ∈ Finset.range (m + 1), ∀ q ∈ Finset.range (m + 1),
      (if hp : 1 ≤ p ∧ p ≤ m ∧ q < m then bezoutianMatrix m A B ⟨p - 1, by omega⟩ ⟨q, hp.2.2⟩ else 0) -
      (if hq : p < m ∧ 1 ≤ q ∧ q ≤ m then bezoutianMatrix m A B ⟨p, hq.1⟩ ⟨q - 1, by omega⟩ else 0) =
      c p q := by
    intro p hp q hq
    have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    simp only [bezoutianMatrix, Matrix.of_apply]
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · rw [dite_eq_left (show p < m ∧ 1 ≤ q ∧ q ≤ m by omega)]
      by_cases hp0 : p = 0
      · subst hp0
        rw [dite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ m ∧ q < m)), zero_sub]
        simp only [Nat.min_eq_left (Nat.zero_le _), Nat.zero_add, Finset.range_one,
          Finset.sum_singleton, Nat.sub_zero, show q - 1 + 1 = q by omega]
        simp [c]
      · by_cases hqm' : q < m
        · rw [dite_eq_left (show 1 ≤ p ∧ p ≤ m ∧ q < m by omega),
            Nat.min_eq_left (by omega : p - 1 ≤ q),
            Nat.min_eq_left (by omega : p ≤ q - 1), show p - 1 + 1 = p by omega,
            Finset.sum_range_succ (n := p)]
          have hsame : ∑ k ∈ Finset.range p,
              (A.coeff (p - 1 + q + 1 - k) * B.coeff k - A.coeff k * B.coeff (p - 1 + q + 1 - k)) =
              ∑ k ∈ Finset.range p,
              (A.coeff (p + (q - 1) + 1 - k) * B.coeff k - A.coeff k * B.coeff (p + (q - 1) + 1 - k)) :=
            Finset.sum_congr rfl fun k _ => by rw [show p - 1 + q + 1 = p + (q - 1) + 1 by omega]
          rw [hsame, sub_add_eq_sub_sub, sub_self, zero_sub, show p + (q - 1) + 1 - p = q by omega]
          simp [c]
        · rw [dite_eq_right (by omega : ¬ (1 ≤ p ∧ p ≤ m ∧ q < m)), zero_sub,
            Nat.min_eq_left (by omega : p ≤ q - 1), Finset.sum_range_succ (n := p)]
          have hzero : ∑ k ∈ Finset.range p,
              (A.coeff (p + (q - 1) + 1 - k) * B.coeff k - A.coeff k * B.coeff (p + (q - 1) + 1 - k)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkp := Finset.mem_range.mp hk
            have hbig : m < p + (q - 1) + 1 - k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hbig),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hbig)]; ring
          rw [hzero, zero_add, show p + (q - 1) + 1 - p = q by omega]
          simp [c]
    · simp only [c, sub_self]
      by_cases hp0 : p = 0
      · subst hp0
        rw [dite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ m ∧ 0 < m)),
          dite_eq_right (by omega : ¬ (0 < m ∧ 1 ≤ 0 ∧ 0 ≤ m)), sub_self]
      · by_cases hpm' : p < m
        · rw [dite_eq_left (show 1 ≤ p ∧ p ≤ m ∧ p < m by omega),
            dite_eq_left (show p < m ∧ 1 ≤ p ∧ p ≤ m by omega), min_comm (p - 1) p,
            show p - 1 + p + 1 = p + (p - 1) + 1 by omega, sub_self]
        · rw [dite_eq_right (by omega : ¬ (1 ≤ p ∧ p ≤ m ∧ p < m)),
            dite_eq_right (by omega : ¬ (p < m ∧ 1 ≤ p ∧ p ≤ m)), sub_self]
    · rw [dite_eq_left (show 1 ≤ p ∧ p ≤ m ∧ q < m by omega)]
      by_cases hq0 : q = 0
      · subst hq0
        rw [dite_eq_right (by omega : ¬ (p < m ∧ 1 ≤ 0 ∧ 0 ≤ m)), sub_zero]
        simp only [Nat.min_eq_right (Nat.zero_le _), Nat.zero_add, Finset.range_one,
          Finset.sum_singleton, Nat.sub_zero, show p - 1 + 0 + 1 = p by omega]
        simp [c]
      · by_cases hpm' : p < m
        · rw [dite_eq_left (show p < m ∧ 1 ≤ q ∧ q ≤ m by omega),
            Nat.min_eq_right (by omega : q ≤ p - 1),
            Nat.min_eq_right (by omega : q - 1 ≤ p), show q - 1 + 1 = q by omega,
            Finset.sum_range_succ (n := q)]
          have hsame : ∑ k ∈ Finset.range q,
              (A.coeff (p - 1 + q + 1 - k) * B.coeff k - A.coeff k * B.coeff (p - 1 + q + 1 - k)) =
              ∑ k ∈ Finset.range q,
              (A.coeff (p + (q - 1) + 1 - k) * B.coeff k - A.coeff k * B.coeff (p + (q - 1) + 1 - k)) :=
            Finset.sum_congr rfl fun k _ => by rw [show p - 1 + q + 1 = p + (q - 1) + 1 by omega]
          rw [hsame, add_sub_cancel_left, show p - 1 + q + 1 - q = p by omega]
        · rw [dite_eq_right (by omega : ¬ (p < m ∧ 1 ≤ q ∧ q ≤ m)), sub_zero,
            Nat.min_eq_right (by omega : q ≤ p - 1), Finset.sum_range_succ (n := q)]
          have hzero : ∑ k ∈ Finset.range q,
              (A.coeff (p - 1 + q + 1 - k) * B.coeff k - A.coeff k * B.coeff (p - 1 + q + 1 - k)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkq := Finset.mem_range.mp hk
            have hbig : m < p - 1 + q + 1 - k := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hbig),
              Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hbig)]; ring
          rw [hzero, zero_add, show p - 1 + q + 1 - q = p by omega]
  rw [hcoeff_match (fun i j => bezoutianMatrix m A B i j)]
  have hrew : ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1),
        ((if hp : 1 ≤ p ∧ p ≤ m ∧ q < m then bezoutianMatrix m A B ⟨p - 1, by omega⟩ ⟨q, hp.2.2⟩ else 0) -
         (if hq : p < m ∧ 1 ≤ q ∧ q ≤ m then bezoutianMatrix m A B ⟨p, hq.1⟩ ⟨q - 1, by omega⟩ else 0)) *
          s ^ p * t ^ q =
      ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1), c p q * s ^ p * t ^ q :=
    Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => by rw [hterm p hp q hq]
  have h1 : ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1), c p q * s ^ p * t ^ q =
      (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1), A.coeff p * B.coeff q * s ^ p * t ^ q) -
      (∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (m + 1), A.coeff q * B.coeff p * s ^ p * t ^ q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => by simp only [c]; ring
  rw [hrew, h1, Finset.sum_comm (s := Finset.range (m + 1)) (t := Finset.range (m + 1))
    (f := fun p q => A.coeff q * B.coeff p * s ^ p * t ^ q)]
  congr 1
  · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hA),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hB), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  · rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hA),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hB), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

private lemma poly_eq_zero_of_eval_eq_zero_all {p : Polynomial ℝ}
    (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hne
  let S : Finset ℝ := Finset.image (fun i : Fin (p.natDegree + 1) => (i.val : ℝ)) Finset.univ
  have hScard : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j hij => Fin.ext (Nat.cast_injective hij)),
      Finset.card_fin]
  have hsub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hx]
      exact Nat.one_le_iff_ne_zero.mpr
        (Multiset.count_pos.mpr ((Polynomial.mem_roots hne).mpr (h x))).ne'
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hle : p.natDegree + 1 ≤ p.roots.card := by
    calc p.natDegree + 1 = S.val.card := hScard.symm
      _ ≤ p.roots.card := Multiset.card_le_card hsub
  omega

/-- Hermite–Biehler Bézoutian positive semidefiniteness from strict interlacing. -/
theorem bezoutian_posSemidef_of_interlacing {m : ℕ} (hm : 1 ≤ m)
    (A B : Polynomial ℝ) (cA cB : ℝ) (hcA : 0 < cA) (hcB : 0 < cB)
    (t : Fin m → ℝ) (ht : StrictMono t)
    (s : Fin (m - 1) → ℝ) (_hs : StrictMono s)
    (hinter : ∀ (j : Fin (m - 1)) (j1 j2 : Fin m),
      j1.val = j.val → j2.val = j.val + 1 → t j1 < s j ∧ s j < t j2)
    (hA : A = C cA * ∏ r : Fin m, (X - C (t r)))
    (hB : B = C cB * ∏ j : Fin (m - 1), (X - C (s j))) :
    (bezoutianMatrix m A B).PosSemidef := by
  let L : Fin m → Polynomial ℝ := fun r => ∏ k ∈ Finset.univ.erase r, (X - C (t k))
  have hL_deg : ∀ r, (L r).natDegree ≤ m - 1 := fun r => by
    calc (L r).natDegree ≤ ∑ k ∈ Finset.univ.erase r, (X - C (t k)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = ∑ _k ∈ Finset.univ.erase r, 1 := Finset.sum_congr rfl fun k _ => Polynomial.natDegree_X_sub_C _
      _ = m - 1 := by simp [Finset.card_erase_of_mem]
  have hL_eval_tr : ∀ r : Fin m,
      (L r).eval (t r) ≠ 0 ∧ 0 < (-1 : ℝ) ^ (m - 1 - r.val) * (L r).eval (t r) := by
    intro r
    have hev : (L r).eval (t r) = ∏ k ∈ Finset.univ.erase r, (t r - t k) := by
      simp [L, Polynomial.eval_prod]
    rw [hev]
    let Slo := (Finset.univ.erase r).filter (fun k => k < r)
    let Shi := (Finset.univ.erase r).filter (fun k => r < k)
    have hunion : Finset.univ.erase r = Slo ∪ Shi := by
      ext k; simp only [Slo, Shi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h => (lt_or_gt_of_ne h).elim (fun h' => Or.inl ⟨h, h'⟩) (fun h' => Or.inr ⟨h, h'⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint Slo Shi := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact absurd (lt_trans (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2) (lt_irrefl k)
    have hShi_card : Shi.card = m - 1 - r.val := by
      have hbij : Shi.card = (Finset.Ioo r.val m).card := by
        refine Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
          (fun k₁ _ k₂ _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, (Finset.mem_Ioo.mp hn).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by intro h; exact (Finset.mem_Ioo.mp hn).1.ne' (congrArg Fin.val h), Finset.mem_univ _⟩,
              (Finset.mem_Ioo.mp hn).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ioo]; omega
    have hprod_pos : 0 < (-1 : ℝ) ^ (m - 1 - r.val) * ∏ k ∈ Finset.univ.erase r, (t r - t k) := by
      rw [hunion, Finset.prod_union hdisj, ← hShi_card,
        show (-1 : ℝ) ^ Shi.card = ∏ _k ∈ Shi, (-1 : ℝ) by simp]
      rw [mul_left_comm, ← Finset.prod_mul_distrib]
      refine mul_pos (Finset.prod_pos fun k hk => sub_pos.mpr (ht (Finset.mem_filter.mp hk).2))
        (Finset.prod_pos fun k hk => by linarith [ht (Finset.mem_filter.mp hk).2])
    exact ⟨fun h0 => by rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos, hprod_pos⟩
  have hB_eval_tr : ∀ r : Fin m, 0 < (-1 : ℝ) ^ (m - 1 - r.val) * B.eval (t r) := by
    intro r
    rw [hB, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    let Jlo := (Finset.univ : Finset (Fin (m - 1))).filter (fun j => j.val < r.val)
    let Jhi := (Finset.univ : Finset (Fin (m - 1))).filter (fun j => r.val ≤ j.val)
    have hunion : (Finset.univ : Finset (Fin (m - 1))) = Jlo ∪ Jhi := by
      ext j; simp only [Jlo, Jhi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (true_iff _).mpr (lt_or_ge j.val r.val)
    have hdisj : Disjoint Jlo Jhi := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact absurd (Finset.mem_filter.mp h1).2 (not_lt.mpr (Finset.mem_filter.mp h2).2)
    have hJhi_card : Jhi.card = m - 1 - r.val := by
      have hbij : Jhi.card = (Finset.Ico r.val (m - 1)).card := by
        refine Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]
    rw [hunion, Finset.prod_union hdisj, ← hJhi_card,
      show (-1 : ℝ) ^ Jhi.card = ∏ _j ∈ Jhi, (-1 : ℝ) by simp]
    have hrearr : (∏ _j ∈ Jhi, (-1 : ℝ)) * (cB * ((∏ j ∈ Jlo, (t r - s j)) * (∏ j ∈ Jhi, (t r - s j)))) =
        cB * (∏ j ∈ Jlo, (t r - s j)) * (∏ j ∈ Jhi, (-(t r - s j))) := by
      have hneg : (∏ _j ∈ Jhi, (-1 : ℝ)) * (∏ j ∈ Jhi, (t r - s j)) = ∏ j ∈ Jhi, -(t r - s j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => by ring
      rw [← hneg]; ring
    rw [hrearr]
    refine mul_pos (mul_pos hcB (Finset.prod_pos fun j hj => ?_)) (Finset.prod_pos fun j hj => ?_)
    · have hjlt : j.val < r.val := (Finset.mem_filter.mp hj).2
      have h2 := (hinter j ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ rfl rfl).2
      have hle : (⟨j.val + 1, by omega⟩ : Fin m) ≤ r := by simp [Fin.le_def]; omega
      exact sub_pos.mpr (lt_of_lt_of_le h2 (ht.monotone hle))
    · have hjge : r.val ≤ j.val := (Finset.mem_filter.mp hj).2
      have h1 := (hinter j ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ rfl rfl).1
      have hle : r ≤ (⟨j.val, by omega⟩ : Fin m) := by simp [Fin.le_def]; omega
      linarith [lt_of_le_of_lt (ht.monotone hle) h1]
  let w : Fin m → ℝ := fun r => cA * B.eval (t r) / (L r).eval (t r)
  have hw_pos : ∀ r : Fin m, 0 < w r := fun r => by
    have hprod : 0 < (cA * B.eval (t r)) * (L r).eval (t r) := by
      have hsq : (-1 : ℝ) ^ (m - 1 - r.val) * (-1 : ℝ) ^ (m - 1 - r.val) = 1 := by
        rw [← mul_pow]; norm_num
      have heq : (cA * B.eval (t r)) * (L r).eval (t r) =
          cA * (((-1 : ℝ) ^ (m - 1 - r.val) * B.eval (t r)) *
            ((-1 : ℝ) ^ (m - 1 - r.val) * (L r).eval (t r))) := by
        calc (cA * B.eval (t r)) * (L r).eval (t r)
            = cA * (B.eval (t r) * (L r).eval (t r)) * 1 := by ring
          _ = cA * (B.eval (t r) * (L r).eval (t r)) *
              ((-1 : ℝ) ^ (m - 1 - r.val) * (-1 : ℝ) ^ (m - 1 - r.val)) := by rw [hsq]
          _ = _ := by ring
      rw [heq]
      exact mul_pos hcA (mul_pos (hB_eval_tr r) (hL_eval_tr r).2)
    exact div_pos_iff.mpr (by
      rcases lt_or_gt_of_ne (hL_eval_tr r).1 with hlt | hgt
      · right; exact ⟨by nlinarith, hlt⟩
      · left; exact ⟨by nlinarith, hgt⟩)
  have hB_interp : B = ∑ r : Fin m, C (B.eval (t r) / (L r).eval (t r)) * L r := by
    let diff := B - ∑ r : Fin m, C (B.eval (t r) / (L r).eval (t r)) * L r
    have hdiff_deg : diff.natDegree ≤ m - 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
      · rw [hB]
        calc (C cB * ∏ j : Fin (m - 1), (X - C (s j))).natDegree
            ≤ (∏ j : Fin (m - 1), (X - C (s j))).natDegree :=
              le_trans Polynomial.natDegree_mul_le (by simp)
          _ ≤ ∑ j : Fin (m - 1), (X - C (s j)).natDegree := Polynomial.natDegree_prod_le _ _
          _ = m - 1 := by simp
      · refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_le]
        exact ⟨Nat.zero_le _, fun r _ => le_trans Polynomial.natDegree_mul_le (by simp [hL_deg r])⟩
    have hdiff_zero : ∀ r : Fin m, diff.eval (t r) = 0 := fun r => by
      simp only [diff, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [Finset.sum_eq_single r]
      · rw [div_mul_cancel₀ _ (hL_eval_tr r).1, sub_self]
      · intro k _ hkr
        have hLk : (L k).eval (t r) = 0 := by
          simp only [L, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr.symm, Finset.mem_univ _⟩) (by simp)
        rw [hLk, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hdiff_eq0 : diff = 0 := by
      by_contra hne
      have hcard_le : diff.roots.card ≤ m - 1 := le_trans (Polynomial.card_roots' diff) hdiff_deg
      have hsub : (Finset.univ.image t).val ≤ diff.roots := by
        rw [Multiset.le_iff_count]
        intro x
        by_cases hx : x ∈ Finset.univ.image t
        · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx]
          rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
          exact Nat.one_le_iff_ne_zero.mpr
            (Multiset.count_pos.mpr ((Polynomial.mem_roots hne).mpr (hdiff_zero r))).ne'
        · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
      have hm_le : m ≤ diff.roots.card := by
        calc m = (Finset.univ.image t).card := by
              rw [Finset.card_image_of_injective _ ht.injective, Finset.card_fin]
          _ = (Finset.univ.image t).val.card := rfl
          _ ≤ diff.roots.card := Multiset.card_le_card hsub
      omega
    exact sub_eq_zero.mp hdiff_eq0
  have hA_deg : A.natDegree ≤ m := by
    rw [hA]
    calc (C cA * ∏ r : Fin m, (X - C (t r))).natDegree
        ≤ (∏ r : Fin m, (X - C (t r))).natDegree := le_trans Polynomial.natDegree_mul_le (by simp)
      _ ≤ ∑ r : Fin m, (X - C (t r)).natDegree := Polynomial.natDegree_prod_le _ _
      _ = m := by simp
  have hB_deg : B.natDegree ≤ m := by
    rw [hB]
    calc (C cB * ∏ j : Fin (m - 1), (X - C (s j))).natDegree
        ≤ (∏ j : Fin (m - 1), (X - C (s j))).natDegree :=
          le_trans Polynomial.natDegree_mul_le (by simp)
      _ ≤ ∑ j : Fin (m - 1), (X - C (s j)).natDegree := Polynomial.natDegree_prod_le _ _
      _ = m - 1 := by simp
      _ ≤ m := Nat.sub_le m 1
  let N : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j => ∑ r : Fin m, w r * (L r).coeff i.val * (L r).coeff j.val)
  have hMN_eval : ∀ x y : ℝ,
      ∑ i : Fin m, ∑ j : Fin m, bezoutianMatrix m A B i j * x ^ i.val * y ^ j.val =
      ∑ i : Fin m, ∑ j : Fin m, N i j * x ^ i.val * y ^ j.val := by
    have hne_eq : ∀ x y : ℝ, x ≠ y →
        ∑ i : Fin m, ∑ j : Fin m, bezoutianMatrix m A B i j * x ^ i.val * y ^ j.val =
        ∑ i : Fin m, ∑ j : Fin m, N i j * x ^ i.val * y ^ j.val := by
      intro x y hxy
      apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
      rw [bezoutian_eval_eq hA_deg hB_deg x y]
      have hN_eval : ∑ i : Fin m, ∑ j : Fin m, N i j * x ^ i.val * y ^ j.val =
          ∑ r : Fin m, w r * (L r).eval x * (L r).eval y := by
        have hLe : ∀ (r : Fin m) (z : ℝ), (L r).eval z = ∑ i : Fin m, (L r).coeff i.val * z ^ i.val := by
          intro r z
          have hlt : (L r).natDegree < m := lt_of_le_of_lt (hL_deg r) (by omega)
          rw [Polynomial.eval_eq_sum_range' hlt]
          exact (Fin.sum_univ_eq_sum_range (fun k => (L r).coeff k * z ^ k) m).symm
        calc
          ∑ i : Fin m, ∑ j : Fin m, N i j * x ^ i.val * y ^ j.val
              = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin m,
                  w r * (L r).coeff i.val * (L r).coeff j.val * x ^ i.val * y ^ j.val := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                simp only [N, Matrix.of_apply, Finset.sum_mul]
          _ = ∑ i : Fin m, ∑ r : Fin m, ∑ j : Fin m,
                  w r * (L r).coeff i.val * (L r).coeff j.val * x ^ i.val * y ^ j.val :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ r : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                  w r * (L r).coeff i.val * (L r).coeff j.val * x ^ i.val * y ^ j.val :=
                Finset.sum_comm
          _ = ∑ r : Fin m, w r * (L r).eval x * (L r).eval y := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [hLe r x, hLe r y, Finset.mul_sum (a := w r), Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
      rw [hN_eval, Finset.mul_sum]
      have hAL : ∀ (r : Fin m) (z : ℝ), A.eval z = cA * (z - t r) * (L r).eval z := by
        intro r z
        rw [hA, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        simp only [L, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        ring
      conv_lhs => rw [hB_interp]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hAL r x, hAL r y]; simp only [w]; ring
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have hcont1 : Continuous (fun z : ℝ =>
          ∑ i : Fin m, ∑ j : Fin m, bezoutianMatrix m A B i j * z ^ i.val * x ^ j.val) := by
        fun_prop
      have hcont2 : Continuous (fun z : ℝ =>
          ∑ i : Fin m, ∑ j : Fin m, N i j * z ^ i.val * x ^ j.val) := by
        fun_prop
      have harg : Tendsto (fun k : ℕ => x + ((k : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
        have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [add_zero] using tendsto_const_nhds (x := x).add h0
      exact tendsto_nhds_unique (hcont1.continuousAt.tendsto.comp harg)
        ((hcont2.continuousAt.tendsto.comp harg).congr fun k =>
          (hne_eq _ _ (by have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity); linarith)).symm)
    · exact hne_eq x y hxy
  have hMN : bezoutianMatrix m A B = N := by
    have hpoly_zero : ∀ (P : Matrix (Fin m) (Fin m) ℝ),
        (∀ x y : ℝ, ∑ i : Fin m, ∑ j : Fin m, P i j * x ^ i.val * y ^ j.val = 0) →
        P = 0 := by
      intro P hP
      ext i j
      have hcol : ∀ y : ℝ, ∑ j' : Fin m, P i j' * y ^ j'.val = 0 := by
        intro y
        let py : Polynomial ℝ := ∑ i' : Fin m, C (∑ j' : Fin m, P i' j' * y ^ j'.val) * X ^ i'.val
        have hpy0 : py = 0 := poly_eq_zero_of_eval_eq_zero_all fun x => by
          simp only [py, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
          simpa only [mul_right_comm] using hP x y
        have hc := congrArg (fun p => p.coeff i.val) hpy0
        simp only [py, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero] at hc
        rw [Finset.sum_eq_single i] at hc
        · simpa using hc
        · intro i' _ hne; exact ite_eq_right (fun h => hne (Fin.ext h.symm))
        · intro h; exact absurd (Finset.mem_univ i) h
      let pi : Polynomial ℝ := ∑ j' : Fin m, C (P i j') * X ^ j'.val
      have hpi0 : pi = 0 := poly_eq_zero_of_eval_eq_zero_all fun y => by
        simp only [pi, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact hcol y
      have hc := congrArg (fun p => p.coeff j.val) hpi0
      simp only [pi, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa using hc
      · intro j' _ hne; exact ite_eq_right (fun h => hne (Fin.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ j) h
    exact sub_eq_zero.mp (hpoly_zero (bezoutianMatrix m A B - N) fun x y => by
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hMN_eval x y))
  rw [hMN, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [N, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => by ring
  · intro u
    have hquad : star u ⬝ᵥ N.mulVec u =
        ∑ r : Fin m, w r * (∑ i : Fin m, (L r).coeff i.val * u i) ^ 2 := by
      calc
        star u ⬝ᵥ N.mulVec u
            = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin m,
                w r * (L r).coeff i.val * (L r).coeff j.val * u i * u j := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, N, Matrix.of_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ i : Fin m, ∑ r : Fin m, ∑ j : Fin m,
                w r * (L r).coeff i.val * (L r).coeff j.val * u i * u j :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ r : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                w r * (L r).coeff i.val * (L r).coeff j.val * u i * u j :=
              Finset.sum_comm
        _ = ∑ r : Fin m, w r * (∑ i : Fin m, (L r).coeff i.val * u i) ^ 2 := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hw_pos r).le (sq_nonneg _)

end BLS082

end
