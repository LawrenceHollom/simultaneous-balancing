import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
set_option maxHeartbeats 1000000

/-! Finite probability without measure theory.  Averages are over independent
fair bits, retaining multiplicity even when some vectors are zero. -/
namespace KomlosSteinitz
noncomputable section

variable {α β : Type*}

/-- The arithmetic mean over all choices of independently flipping each entry. -/
def avg (flip : α → α) : List α → (List α → ℝ) → ℝ
  | [], f => f []
  | x :: xs, f =>
      (avg flip xs (fun ys => f (x :: ys)) +
       avg flip xs (fun ys => f (flip x :: ys))) / 2

/-- A deterministic bit word. `true` means flip. Only equal-length words
are used in the theorems below. -/
def signed (flip : α → α) : List α → List Bool → List α
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, b :: bs => (if b then flip x else x) :: signed flip xs bs

def ind (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

@[simp] theorem ind_true : ind True = 1 := by simp [ind]
@[simp] theorem ind_false : ind False = 0 := by simp [ind]

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  classical
  by_cases h : p <;> simp [ind, h]

theorem ind_add_not (p : Prop) : ind p + ind (¬p) = 1 := by
  classical
  by_cases h : p <;> simp [ind, h]

theorem ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem avg_mono (flip : α → α) (xs : List α) (f g : List α → ℝ)
    (h : ∀ ys, f ys ≤ g ys) : avg flip xs f ≤ avg flip xs g := by
  induction xs generalizing f g with
  | nil => exact h []
  | cons x xs ih =>
    simp only [avg]
    have h₁ := ih (fun ys => f (x :: ys)) (fun ys => g (x :: ys))
      (fun ys => h (x :: ys))
    have h₂ := ih (fun ys => f (flip x :: ys)) (fun ys => g (flip x :: ys))
      (fun ys => h (flip x :: ys))
    linarith

@[simp] theorem avg_const (flip : α → α) (xs : List α) (c : ℝ) :
    avg flip xs (fun _ => c) = c := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [avg, ih]; ring

theorem avg_nonneg (flip : α → α) (xs : List α) (f : List α → ℝ)
    (h : ∀ ys, 0 ≤ f ys) : 0 ≤ avg flip xs f := by
  simpa only [avg_const] using avg_mono flip xs (fun _ => 0) f h

theorem avg_add (flip : α → α) (xs : List α) (f g : List α → ℝ) :
    avg flip xs (fun ys => f ys + g ys) = avg flip xs f + avg flip xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih => simp only [avg, ih]; ring

theorem avg_mul (flip : α → α) (xs : List α) (c : ℝ) (f : List α → ℝ) :
    avg flip xs (fun ys => c * f ys) = c * avg flip xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp only [avg, ih]; ring

theorem avg_midpoint (flip : α → α) (xs : List α) (f g : List α → ℝ) :
    avg flip xs (fun ys => (f ys + g ys) / 2) =
      (avg flip xs f + avg flip xs g) / 2 := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih => simp only [avg, ih]; ring

theorem avg_append (flip : α → α) (xs zs : List α) (f : List α → ℝ) :
    avg flip (xs ++ zs) f =
      avg flip xs (fun ys => avg flip zs (fun ws => f (ys ++ ws))) := by
  induction xs generalizing f with
  | nil => simp [avg]
  | cons x xs ih => simp only [List.cons_append, avg, ih]

theorem avg_flip_all (flip : α → α) (hf : Function.Involutive flip)
    (xs : List α) (f : List α → ℝ) :
    avg flip xs (fun ys => f (ys.map flip)) = avg flip xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [avg, List.map_cons, hf x]
    rw [ih (fun ys => f (flip x :: ys)), ih (fun ys => f (x :: ys)), add_comm]

/-- The mass of any single bit word is at least 2^(-length), in the
form that avoids dividing by a power. No injectivity of `signed` is assumed. -/
theorem avg_ge_word (flip : α → α) (xs : List α) (bs : List Bool)
    (hlen : bs.length = xs.length) (f : List α → ℝ)
    (hn : ∀ ys, 0 ≤ f ys) :
    f (signed flip xs bs) ≤ (2 : ℝ)^xs.length * avg flip xs f := by
  induction xs generalizing bs f with
  | nil => simp [signed, avg]
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hl : bs.length = xs.length := by simpa using hlen
      have hp := ih bs hl (fun ys => f (x :: ys)) (fun ys => hn _)
      have hm := ih bs hl (fun ys => f (flip x :: ys)) (fun ys => hn _)
      have hnp := avg_nonneg flip xs (fun ys => f (x :: ys)) (fun ys => hn _)
      have hnm := avg_nonneg flip xs (fun ys => f (flip x :: ys)) (fun ys => hn _)
      have hpow : 0 ≤ (2 : ℝ)^xs.length := by positivity
      cases b
      · simp [signed, avg, pow_succ]
        nlinarith [mul_nonneg hpow hnm]
      · simp [signed, avg, pow_succ]
        nlinarith [mul_nonneg hpow hnp]

theorem signed_map (flip : α → α) (flip' : β → β) (g : α → β)
    (hg : ∀ x, g (flip x) = flip' (g x)) (xs : List α) (bs : List Bool) :
    (signed flip xs bs).map g = signed flip' (xs.map g) bs := by
  induction xs generalizing bs with
  | nil => simp [signed]
  | cons x xs ih =>
    cases bs with
    | nil => simp [signed]
    | cons b bs => cases b <;> simp [signed, hg, ih]

/-- Explicit enumeration of all bit words. This list contains each possible
sequence once; `avg_eq_words` gives its arithmetic mean. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (List.cons false) ++ (words n).map (List.cons true)

@[simp] theorem words_length (n : ℕ) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, pow_succ, Nat.mul_two]

theorem words_mem_iff (n : ℕ) (bs : List Bool) :
    bs ∈ words n ↔ bs.length = n := by
  induction n generalizing bs with
  | zero => simp [words]
  | succ n ih =>
    cases bs with
    | nil => simp [words]
    | cons b bs => cases b <;> simp [words, ih, List.mem_map]

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    refine List.Nodup.append ?_ ?_ ?_
    · apply List.Nodup.map _ ih
      intro x y h
      simpa using h
    · apply List.Nodup.map _ ih
      intro x y h
      simpa using h
    · intro w hw hw'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hw'
      cases he

theorem avg_eq_words (flip : α → α) (xs : List α) (f : List α → ℝ) :
    avg flip xs f =
      ((words xs.length).map (fun bs => f (signed flip xs bs))).sum /
        (2 : ℝ)^xs.length := by
  induction xs generalizing f with
  | nil => simp [avg, words, signed]
  | cons x xs ih =>
    simp [avg, ih, words, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, signed, pow_succ]
    field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The arithmetic average of a predicate is the normalized number of
successful words, with no quotienting by the resulting vector sums. -/
def countWords (flip : α → α) (xs : List α) (P : List α → Prop) : ℕ := by
  classical
  exact ((words xs.length).filter (fun bs => decide (P (signed flip xs bs)))).length

theorem sum_ind_filter (xs : List α) (P : α → Prop) :
    (xs.map (fun x => ind (P x))).sum =
      (((xs.filter (fun x => @decide (P x) (Classical.propDecidable (P x)))).length : ℕ) : ℝ) := by
  classical
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : P x
    · simp [h, ih, Nat.cast_add, add_comm]
    · simp [h, ih]

theorem avg_eq_count (flip : α → α) (xs : List α) (P : List α → Prop) :
    avg flip xs (fun ys => ind (P ys)) = (countWords flip xs P : ℝ)/(2 : ℝ)^xs.length := by
  classical
  rw [avg_eq_words]
  unfold countWords
  rw [sum_ind_filter]

/-- Independently sample all signs within each block. -/
def bavg [Neg α] : List (List α) → (List (List α) → ℝ) → ℝ
  | [], f => f []
  | b :: bs, f => avg Neg.neg b (fun y => bavg bs (fun ys => f (y :: ys)))

def allLocal (p : List α → Prop) : List (List α) → Prop
  | [] => True
  | b :: bs => p b ∧ allLocal p bs

def flipBlock [Neg α] (b : List α) : List α := b.map Neg.neg

theorem bavg_const [Neg α] (bs : List (List α)) (c : ℝ) :
    bavg bs (fun _ => c) = c := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [bavg, ih, avg_const]

theorem bavg_mono_len [Neg α] (bs : List (List α)) (f g : List (List α) → ℝ)
    (h : ∀ ys, ys.length = bs.length → f ys ≤ g ys) : bavg bs f ≤ bavg bs g := by
  induction bs generalizing f g with
  | nil => exact h [] rfl
  | cons b bs ih =>
    simp only [bavg]
    apply avg_mono
    intro y
    apply ih
    intro ys hl
    exact h (y :: ys) (by simp [hl])

theorem bavg_mul [Neg α] (bs : List (List α)) (c : ℝ) (f : List (List α) → ℝ) :
    bavg bs (fun ys => c * f ys) = c * bavg bs f := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih => simp only [bavg, ih, avg_mul]

theorem bavg_midpoint [Neg α] (bs : List (List α)) (f g : List (List α) → ℝ) :
    bavg bs (fun ys => (f ys + g ys) / 2) = (bavg bs f + bavg bs g) / 2 := by
  induction bs generalizing f g with
  | nil => rfl
  | cons b bs ih => simp only [bavg, ih, avg_midpoint]

theorem bavg_flatten [Neg α] (bs : List (List α)) (f : List α → ℝ) :
    bavg bs (fun ys => f ys.flatten) = avg Neg.neg bs.flatten f := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    simp only [bavg, List.flatten_cons, avg_append]
    congr 1
    funext ys
    exact ih (fun zs => f (ys ++ zs))

/-- Flipping independent whole blocks after sampling all the internal signs
leaves their joint distribution unchanged. -/
theorem bavg_mix [Neg α] (hneg : ∀ x : α, -(-x) = x)
    (bs : List (List α)) (f : List (List α) → ℝ) :
    bavg bs (fun ys => avg flipBlock ys f) = bavg bs f := by
  induction bs generalizing f with
  | nil => rfl
  | cons b bs ih =>
    simp only [bavg, avg, bavg_midpoint, ih]
    -- Apply invariance to the average in the first block.
    rw [avg_midpoint]
    have h : avg Neg.neg b (fun y => bavg bs (fun zs => f (flipBlock y :: zs))) =
        avg Neg.neg b (fun y => bavg bs (fun zs => f (y :: zs))) :=
      avg_flip_all Neg.neg hneg b (fun y => bavg bs (fun zs => f (y :: zs)))
    rw [h]
    ring

/-- Independent local success probabilities multiply. -/
theorem bavg_local [Neg α] (bs : List (List α)) (p : List α → Prop)
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ b ∈ bs, a ≤ avg Neg.neg b (fun y => ind (p y))) :
    a^bs.length ≤ bavg bs (fun ys => ind (allLocal p ys)) := by
  induction bs with
  | nil => simp [bavg, allLocal]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    have htail : 0 ≤ bavg bs (fun ys => ind (allLocal p ys)) := by
      exact le_trans (pow_nonneg ha _) ht
    simp only [bavg, allLocal, ind_and, bavg_mul]
    have heq : avg Neg.neg b
        (fun y => ind (p y) * bavg bs (fun ys => ind (allLocal p ys))) =
        avg Neg.neg b (fun y => ind (p y)) * bavg bs (fun ys => ind (allLocal p ys)) := by
      calc
        _ = avg Neg.neg b (fun y => bavg bs (fun ys => ind (allLocal p ys)) * ind (p y)) := by
          congr 1
          funext y
          ring
        _ = _ := by rw [avg_mul]; ring
    rw [heq, List.length_cons, pow_succ]
    calc
      a^bs.length * a ≤ bavg bs (fun ys => ind (allLocal p ys)) *
          avg Neg.neg b (fun y => ind (p y)) := mul_le_mul ht hb ha htail
      _ = _ := mul_comm _ _

end
end KomlosSteinitz
