import KomlosSteinitz.FiniteSigns
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option maxHeartbeats 1000000

/-! Coordinate Euclidean space and the elementary maximal inequality.
Squared norms avoid square-root identities in the main probability proof. -/
namespace KomlosSteinitz
noncomputable section
open scoped BigOperators

abbrev Vec (d : ℕ) := Fin d → ℝ
variable {d : ℕ}

def energy (x : Vec d) : ℝ := ∑ j, (x j)^2

def mass : List (Vec d) → ℝ
  | [] => 0
  | x :: xs => energy x + mass xs

@[simp] theorem energy_zero : energy (0 : Vec d) = 0 := by simp [energy]
@[simp] theorem energy_neg (x : Vec d) : energy (-x) = energy x := by
  simp [energy]

theorem energy_nonneg (x : Vec d) : 0 ≤ energy x := by
  unfold energy
  exact Finset.sum_nonneg (fun j _ => sq_nonneg (x j))

theorem mass_nonneg (xs : List (Vec d)) : 0 ≤ mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => exact add_nonneg (energy_nonneg x) ih

theorem mass_append (xs ys : List (Vec d)) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, add_assoc]

theorem energy_parallelogram (x y : Vec d) :
    energy (x+y) + energy (x-y) = 2 * (energy x + energy y) := by
  unfold energy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (x j + y j)^2 + (x j - y j)^2 = 2 * ((x j)^2 + (y j)^2)
  ring

theorem energy_add_le (x y : Vec d) : energy (x+y) ≤ 2*(energy x+energy y) := by
  linarith [energy_parallelogram x y, energy_nonneg (x-y)]

theorem coord_sq_le (x : Vec d) (j : Fin d) : (x j)^2 ≤ energy x := by
  unfold energy
  exact Finset.single_le_sum (f := fun i : Fin d => (x i)^2)
    (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)

def endpointLE (R : ℝ) (x : Vec d) : Prop := ∀ j, |x j| ≤ R

theorem endpoint_of_energy (x : Vec d) {R : ℝ} (hR : 0 ≤ R)
    (hx : energy x ≤ R^2) : endpointLE R x := by
  intro j
  have h := le_trans (coord_sq_le x j) hx
  rw [abs_le]
  constructor
  · by_contra! hn
    have hpos : 0 < (-x j-R)*(-x j+R) := mul_pos (by linarith) (by linarith)
    nlinarith
  · by_contra! hn
    have hpos : 0 < (x j-R)*(x j+R) := mul_pos (by linarith) (by linarith)
    nlinarith

/-- `pathLE B x xs` includes the starting point `x` and every successive
point reached by adding the entries of `xs`. The bound B is squared. -/
def pathLE (B : ℝ) (x : Vec d) : List (Vec d) → Prop
  | [] => energy x ≤ B
  | y :: ys => energy x ≤ B ∧ pathLE B (x+y) ys

theorem path_start {B : ℝ} {x : Vec d} {xs : List (Vec d)}
    (h : pathLE B x xs) : energy x ≤ B := by
  cases xs with
  | nil => exact h
  | cons y ys => exact h.1

theorem path_end {B : ℝ} {x : Vec d} {xs : List (Vec d)}
    (h : pathLE B x xs) : energy (x+xs.sum) ≤ B := by
  induction xs generalizing x with
  | nil => simpa [pathLE] using h
  | cons y ys ih =>
    have he := ih (x := x+y) h.2
    simpa [List.sum_cons, add_assoc] using he

theorem path_mono {B C : ℝ} {x : Vec d} {xs : List (Vec d)}
    (hBC : B ≤ C) (h : pathLE B x xs) : pathLE C x xs := by
  induction xs generalizing x with
  | nil => exact le_trans h hBC
  | cons y ys ih => exact ⟨le_trans h.1 hBC, ih (x := x+y) h.2⟩

theorem path_append (B : ℝ) (x : Vec d) (xs ys : List (Vec d)) :
    pathLE B x (xs ++ ys) ↔ pathLE B x xs ∧ pathLE B (x+xs.sum) ys := by
  induction xs generalizing x with
  | nil =>
    simp only [List.nil_append, pathLE, List.sum_nil, add_zero]
    exact ⟨fun h => ⟨path_start h, h⟩, fun h => h.2⟩
  | cons z zs ih =>
    simp only [List.cons_append, pathLE, List.sum_cons, ← add_assoc, ih]
    tauto

theorem path_neg (B : ℝ) (x : Vec d) (xs : List (Vec d)) :
    pathLE B (-x) (xs.map Neg.neg) ↔ pathLE B x xs := by
  induction xs generalizing x with
  | nil => simp [pathLE]
  | cons y ys ih =>
    simp only [List.map_cons, pathLE, energy_neg]
    rw [show -x + -y = -(x + y) by abel, ih]

theorem path_translate {A B : ℝ} {x y : Vec d} {xs : List (Vec d)}
    (hx : energy x ≤ A) (hy : pathLE B y xs) :
    pathLE (2*(A+B)) (x+y) xs := by
  induction xs generalizing y with
  | nil => exact (energy_add_le x y).trans (by linarith [path_start hy])
  | cons z zs ih =>
    refine ⟨(energy_add_le x y).trans (by linarith [hy.1]), ?_⟩
    simpa only [add_assoc] using ih (y := y+z) hy.2

theorem sum_neg_map (xs : List (Vec d)) : (xs.map Neg.neg).sum = -xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_comm]

theorem sum_flatten (bs : List (List (Vec d))) : bs.flatten.sum = (bs.map List.sum).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [List.flatten_cons, List.sum_append, ih]

/-- The good event in the PDF, with the squared Euclidean radius L²d. -/
def good (R L : ℝ) (xs : List (Vec d)) : Prop :=
  endpointLE R xs.sum ∧ pathLE (L^2 * (d : ℝ)) 0 xs

def probability (R L : ℝ) (xs : List (Vec d)) : ℝ :=
  avg Neg.neg xs (fun ys => ind (good R L ys))

theorem probability_eq_count (R L : ℝ) (xs : List (Vec d)) :
    probability R L xs =
      (countWords Neg.neg xs (good R L) : ℝ)/(2 : ℝ)^xs.length := by
  exact avg_eq_count Neg.neg xs (good R L)

/-- First-crossing maximal inequality, proved by induction over the
binary random-walk tree. No martingale/probability library is needed. -/
theorem maximal_bad (B : ℝ) (_hB : 0 ≤ B) (xs : List (Vec d)) (x : Vec d) :
    B * avg Neg.neg xs (fun ys => ind (¬pathLE B x ys)) ≤ energy x + mass xs := by
  classical
  induction xs generalizing x with
  | nil =>
    by_cases h : energy x ≤ B
    · simpa [avg, pathLE, mass, ind, h] using energy_nonneg x
    · simp [avg, pathLE, mass, ind, h]
      linarith
  | cons y ys ih =>
    by_cases h : energy x ≤ B
    · have hp := ih (x+y)
      have hn := ih (x-y)
      simp only [avg, pathLE, h, true_and, mass, sub_eq_add_neg] at *
      have hpar := energy_parallelogram x y
      rw [sub_eq_add_neg] at hpar
      nlinarith
    · have heq : avg Neg.neg (y :: ys) (fun zs => ind (¬pathLE B x zs)) = 1 := by
        have hf : (fun zs : List (Vec d) => ind (¬pathLE B x zs)) = (fun _ => 1) := by
          funext zs
          have hn : ¬ pathLE B x zs := fun hz => h (path_start hz)
          simp [ind, hn]
        rw [hf, avg_const]
      rw [heq, mul_one]
      linarith [mass_nonneg (y :: ys)]

theorem maximal_good (B : ℝ) (hB : 0 ≤ B) (xs : List (Vec d)) :
    B * (1 - avg Neg.neg xs (fun ys => ind (pathLE B 0 ys))) ≤ mass xs := by
  have ha := maximal_bad B hB xs 0
  rw [energy_zero, zero_add] at ha
  have he : avg Neg.neg xs (fun ys => ind (pathLE B 0 ys)) +
      avg Neg.neg xs (fun ys => ind (¬pathLE B 0 ys)) = 1 := by
    rw [← avg_add]
    simp only [ind_add_not, avg_const]
  rw [show 1 - avg Neg.neg xs (fun ys => ind (pathLE B 0 ys)) =
    avg Neg.neg xs (fun ys => ind (¬pathLE B 0 ys)) by linarith]
  exact ha

/-- Scaling in coordinates (positive scale factor). -/
def scale (s : ℝ) (x : Vec d) : Vec d := fun j => s*x j

@[simp] theorem scale_zero (s : ℝ) : scale s (0 : Vec d) = 0 := by
  funext j; simp [scale]
@[simp] theorem scale_neg (s : ℝ) (x : Vec d) : scale s (-x) = -scale s x := by
  funext j; simp [scale]
@[simp] theorem scale_add (s : ℝ) (x y : Vec d) :
    scale s (x+y) = scale s x + scale s y := by
  funext j; simp [scale, mul_add]

theorem energy_scale (s : ℝ) (x : Vec d) : energy (scale s x) = s^2 * energy x := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [scale, mul_pow]

theorem scale_sum (s : ℝ) (xs : List (Vec d)) :
    (xs.map (scale s)).sum = scale s xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem scale_path (s : ℝ) (B : ℝ) (x : Vec d) (xs : List (Vec d))
    (h : pathLE B x xs) : pathLE (s^2*B) (scale s x) (xs.map (scale s)) := by
  induction xs generalizing x with
  | nil =>
    simp only [List.map_nil, pathLE, energy_scale]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg s)
  | cons y ys ih =>
    simp only [List.map_cons, pathLE, energy_scale]
    refine ⟨mul_le_mul_of_nonneg_left h.1 (sq_nonneg s), ?_⟩
    rw [← scale_add]
    exact ih (x+y) h.2

theorem scale_endpoint {s R : ℝ} (hs : 0 ≤ s) {x : Vec d}
    (h : endpointLE R x) : endpointLE (s*R) (scale s x) := by
  intro j
  simpa [scale, abs_mul, abs_of_nonneg hs] using mul_le_mul_of_nonneg_left (h j) hs

/-- Exact deterministic lemma needed from the analytic part of the PDF. -/
def UnitSigning (K : ℝ) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (xs : List (Vec d)),
    (∀ x ∈ xs, energy x ≤ 1) → ∃ bs : List Bool,
      bs.length = xs.length ∧ good K K (signed Neg.neg xs bs)

/-- The scaled version is proved, rather than added as another hypothesis. -/
theorem scaled_signing {K : ℝ} (hK : UnitSigning K) {d : ℕ} (hd : 0 < d)
    (xs : List (Vec d)) (s : ℝ) (hs : 0 < s)
    (hx : ∀ x ∈ xs, energy x ≤ s^2) :
    ∃ bs : List Bool, bs.length = xs.length ∧
      endpointLE (s*K) (signed Neg.neg xs bs).sum ∧
      pathLE (s^2*(K^2*(d : ℝ))) 0 (signed Neg.neg xs bs) := by
  let ys := xs.map (scale s⁻¹)
  have hy : ∀ y ∈ ys, energy y ≤ 1 := by
    intro y hy
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp hy
    rw [energy_scale]
    calc
      s⁻¹^2 * energy x ≤ s⁻¹^2 * s^2 := mul_le_mul_of_nonneg_left (hx x hmem) (sq_nonneg _)
      _ = 1 := by field_simp [hs.ne']
  obtain ⟨bs, hb, he, hp⟩ := hK d hd ys hy
  have hlen : bs.length = xs.length := by simpa [ys] using hb
  have hback : (signed Neg.neg ys bs).map (scale s) = signed Neg.neg xs bs := by
    rw [signed_map Neg.neg Neg.neg (scale s) (scale_neg s)]
    have hm : ys.map (scale s) = xs := by
      simp only [ys, List.map_map]
      have hf : scale s ∘ scale s⁻¹ = (id : Vec d → Vec d) := by
        funext x j
        simp [scale, ← mul_assoc, mul_inv_cancel₀ hs.ne']
      rw [hf, List.map_id]
    rw [hm]
  refine ⟨bs, hlen, ?_, ?_⟩
  · have hh := scale_endpoint hs.le he
    rw [← scale_sum, hback] at hh
    exact hh
  · have hh := scale_path s _ 0 _ hp
    simpa only [scale_zero, hback] using hh

end
end KomlosSteinitz
