import Mathlib

def wishpool_target_prop : Prop :=
  let a : ℕ → ℤ := fun n =>
    (Nat.card {grid : Fin (n + 1) × Fin 2 → Fin 5 //
      ∀ (r : Fin n) (c : Fin 1),
        Int.natAbs
          (((grid (r.castSucc, c.castSucc)).val : ℤ) +
            ((grid (r.succ, c.succ)).val : ℤ) -
            (((grid (r.castSucc, c.succ)).val : ℤ) +
              ((grid (r.succ, c.castSucc)).val : ℤ))) = 5} : ℤ)
  ∀ n : ℕ, 1 ≤ n → a (n + 4) = 10 * a (n + 2) - 24 * a n
