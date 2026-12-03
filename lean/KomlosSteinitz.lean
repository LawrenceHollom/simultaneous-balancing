import KomlosSteinitz.Simultaneous

namespace KomlosSteinitz

/-- With independent uniform signs, the endpoint and all ordered prefixes
meet their respective bounds with probability at least the stated exponential. -/
theorem probabilistic_komlos_steinitz :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ (d : ℕ), 0 < d → ∀ xs : List (Vec d),
      (∀ x ∈ xs, energy x ≤ 1) → ∀ R L : ℝ, c₀ ≤ R → c₀ ≤ L →
        Real.exp (-C * mass xs / min (R ^ 2) (L ^ 2)) ≤ probability R L xs :=
  main_of_deterministic simultaneous_signing

#print axioms probabilistic_komlos_steinitz

end KomlosSteinitz
