import KomlosSteinitz.Blocking
import Mathlib.Analysis.SpecialFunctions.Exp
set_option maxHeartbeats 1000000

/-! The exact probability lower bound of Theorem 1 in the PDF,
conditional on its simultaneous deterministic signing lemma. -/
namespace KomlosSteinitz
noncomputable section

variable {d : ℕ}

theorem exp_small (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2) :
    Real.exp (-2*x) ≤ 1-x := by
  have he := Real.add_one_le_exp (2*x)
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-x by linarith)
  have hquad : 0 ≤ x*(1-2*x) := mul_nonneg hx (by linarith)
  have hprod : 1 ≤ (1-x)*Real.exp (2*x) := by nlinarith
  rw [show -2*x = -(2*x) by ring, Real.exp_neg, ← one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).2 hprod

theorem exp_two_le_three_eighths : Real.exp (-2) ≤ (3/8 : ℝ) := by
  have he := Real.add_one_le_exp (2 : ℝ)
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  linarith

theorem exp_blocks (n : ℕ) : Real.exp (-2*(n : ℝ)) ≤ (3/8 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show -2*((n : ℝ)+1) = -2*(n : ℝ)+(-2) by ring,
      Real.exp_add, pow_succ]
    exact mul_le_mul ih exp_two_le_three_eighths (Real.exp_pos _).le (by positivity)

theorem probability_mono {R L t : ℝ} (ht : 0 ≤ t) (hR : t ≤ R) (hL : t ≤ L)
    (xs : List (Vec d)) : probability t t xs ≤ probability R L xs := by
  unfold probability
  apply avg_mono
  intro ys
  by_cases h : good t t ys
  · have hs : t^2 ≤ L^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L+t by linarith)]
    have hh : good R L ys := ⟨fun j => (h.1 j).trans hR,
      path_mono (mul_le_mul_of_nonneg_right hs (by positivity)) h.2⟩
    simp [ind, h, hh]
  · simpa [ind, h] using ind_nonneg (good R L ys)

/-- For very small total energy a single maximal inequality suffices.
The dimension appears only in the desired prefix radius. -/
theorem probability_small (hd : 0 < d) {t : ℝ} (ht : 0 < t)
    (xs : List (Vec d)) (hsmall : mass xs / t^2 ≤ 1/2) :
    Real.exp (-2*(mass xs/t^2)) ≤ probability t t xs := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hbound : t^2 ≤ t^2*(d : ℝ) := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hd1)]
  have hgood : avg Neg.neg xs (fun ys => ind (pathLE (t^2) 0 ys)) ≤ probability t t xs := by
    unfold probability
    apply avg_mono
    intro ys
    by_cases h : pathLE (t^2) 0 ys
    · have he : energy ys.sum ≤ t^2 := by simpa using path_end h
      have hg : good t t ys := ⟨endpoint_of_energy ys.sum ht.le he, path_mono hbound h⟩
      simp [ind, h, hg]
    · simpa [ind, h] using ind_nonneg (good t t ys)
  have hmax := maximal_good (t^2) (sq_nonneg t) xs
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hgood 1) (sq_nonneg t)
  have hprob : t^2*(1-probability t t xs) ≤ mass xs := hmul.trans hmax
  have ht2 : 0 < t^2 := by positivity
  have hdiv : 1-probability t t xs ≤ mass xs/t^2 :=
    (le_div_iff₀ ht2).2 (by simpa [mul_comm] using hprob)
  have hx : 0 ≤ mass xs/t^2 := div_nonneg (mass_nonneg xs) ht2.le
  exact (exp_small _ hx hsmall).trans (by linarith)

/-- Main reduction at equal scales. The constant 384 is deliberately loose;
the proof uses a slightly different greedy threshold than the PDF. -/
theorem common_scale {K : ℝ} (hK : UnitSigning K) (hK1 : 1 ≤ K)
    (hd : 0 < d) (xs : List (Vec d))
    (hx : ∀ x ∈ xs, energy x ≤ 1) (t : ℝ) (htK : 16*K ≤ t) :
    Real.exp (-384*K^2*mass xs/t^2) ≤ probability t t xs := by
  have hK0 : 0 < K := by linarith
  have ht : 0 < t := by linarith
  let s : ℝ := t/(4*K)
  let m : ℝ := s^2/4
  have hs : 0 < s := div_pos ht (by positivity)
  have hs4 : 4 ≤ s := by
    change 4 ≤ t/(4*K)
    exact (le_div_iff₀ (show 0 < 4*K by positivity)).2 (by linarith)
  have hm : 0 < m := by dsimp [m]; positivity
  have hm4 : 4 ≤ m := by
    change 4 ≤ s^2/4
    nlinarith [mul_nonneg (sub_nonneg.mpr hs4) (show 0 ≤ s+4 by linarith)]
  have hscale : s*K = t/4 := by dsimp [s]; field_simp [hK0.ne']
  have hsq : s^2 = 4*m := by dsimp [m]; ring
  have hm_eq : m*(64*K^2) = t^2 := by
    dsimp [m, s]
    field_simp [hK0.ne']
    ring
  have hK2 : 1 ≤ K^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK1) (show 0 ≤ K+1 by linarith)]
  have hmt : m ≤ t^2/2 := by
    nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hK2)]
  have hratio : mass xs/m = 64*K^2*(mass xs/t^2) := by
    field_simp [hm.ne', ht.ne']
    rw [← hm_eq]
    ring
  by_cases hsmall : mass xs < m
  · have hsmall' : mass xs/t^2 ≤ 1/2 := by
      apply (div_le_iff₀ (show 0 < t^2 by positivity)).2
      linarith
    have hP := probability_small hd ht xs hsmall'
    apply le_trans _ hP
    apply Real.exp_le_exp.mpr
    have hpos : 0 ≤ mass xs/t^2 := div_nonneg (mass_nonneg xs) (sq_nonneg t)
    have hm := mul_nonneg hpos (show 0 ≤ 384*K^2-2 by linarith)
    calc
      -384*K^2*mass xs/t^2 = -(384*K^2)*(mass xs/t^2) := by ring
      _ ≤ -2*(mass xs/t^2) := by nlinarith
  · let bs := pack m [] xs
    have hflat : bs.flatten = xs := by simpa [bs] using pack_flatten m [] xs
    have hblocks : ∀ b ∈ bs, mass b ≤ m := by
      apply pack_bounds m hm.le [] xs (by simpa [mass] using hm.le)
      intro x hmem
      exact (hx x hmem).trans (by linarith)
    have hc := block_probability hK hK1 hd ht hm hs hsq hscale bs hblocks
    rw [hflat] at hc
    have hcount : (bs.length : ℝ) ≤ 1+2*mass xs/m := by
      simpa [bs, mass] using pack_count m hm [] xs
    have hge : 1 ≤ mass xs/m := (le_div_iff₀ hm).2 (by simpa using le_of_not_gt hsmall)
    have hcount' : (bs.length : ℝ) ≤ 3*(mass xs/m) := by
      rw [show 2*mass xs/m = 2*(mass xs/m) by ring] at hcount
      linarith
    calc
      Real.exp (-384*K^2*mass xs/t^2) ≤ Real.exp (-2*(bs.length : ℝ)) := by
        apply Real.exp_le_exp.mpr
        calc
          -384*K^2*mass xs/t^2 = -6*(mass xs/m) := by rw [hratio]; ring
          _ ≤ -2*(bs.length : ℝ) := by linarith
      _ ≤ (3/8 : ℝ)^bs.length := exp_blocks _
      _ ≤ probability t t xs := hc

/-- Probability theorem, with the original two independent radii. -/
theorem probabilistic_komlos_steinitz_of_signing {K : ℝ}
    (hK : UnitSigning K) (hK1 : 1 ≤ K)
    (d : ℕ) (hd : 0 < d) (xs : List (Vec d))
    (hx : ∀ x ∈ xs, energy x ≤ 1) (R L : ℝ)
    (hR : 16*K ≤ R) (hL : 16*K ≤ L) :
    Real.exp (-384*K^2*mass xs / min (R^2) (L^2)) ≤ probability R L xs := by
  let t := min R L
  have htK : 16*K ≤ t := le_min hR hL
  have ht : 0 ≤ t := by linarith
  have hmin : t^2 = min (R^2) (L^2) := by
    by_cases h : R ≤ L
    · have hR0 : 0 ≤ R := by linarith
      have hsq : R^2 ≤ L^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ L+R by linarith)]
      simp [t, min_eq_left h, min_eq_left hsq]
    · have h' : L ≤ R := le_of_not_ge h
      have hsq : L^2 ≤ R^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ R+L by linarith)]
      simp [t, min_eq_right h', min_eq_right hsq]
  rw [← hmin]
  exact (common_scale hK hK1 hd xs hx t htK).trans
    (probability_mono ht (min_le_left R L) (min_le_right R L) xs)

/-- Quantifiers matching the PDF, with the deterministic existence theorem
 explicitly passed as a hypothesis. No additional unproved declarations. -/
theorem main_of_deterministic (hdet : ∃ K : ℝ, 1 ≤ K ∧ UnitSigning K) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ (d : ℕ), 0 < d → ∀ xs : List (Vec d),
      (∀ x ∈ xs, energy x ≤ 1) → ∀ R L : ℝ, c₀ ≤ R → c₀ ≤ L →
        Real.exp (-C*mass xs / min (R^2) (L^2)) ≤ probability R L xs := by
  obtain ⟨K, hK1, hK⟩ := hdet
  have hk : 0 < K := by linarith
  refine ⟨16*K, 384*K^2, by linarith, by positivity, ?_⟩
  intro d hd xs hx R L hR hL
  simpa only [neg_mul] using
    probabilistic_komlos_steinitz_of_signing hK hK1 d hd xs hx R L hR hL

#print axioms main_of_deterministic

end
end KomlosSteinitz
