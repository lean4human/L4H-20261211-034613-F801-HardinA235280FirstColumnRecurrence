import Target

open scoped BigOperators

private abbrev Hardin.Row := Fin 2 → Fin 5

private def Hardin.delta (x : Hardin.Row) : ℤ :=
  (x 0).val - (x 1).val

private def Hardin.adj (x y : Hardin.Row) : Prop :=
  (Hardin.delta x - Hardin.delta y).natAbs = 5

private instance Hardin.adjDecidable (x y : Hardin.Row) : Decidable (Hardin.adj x y) :=
  inferInstanceAs (Decidable (_ = _))

private def Hardin.Path (n : ℕ) :=
  { A : Fin (n + 1) → Hardin.Row // ∀ i : Fin n, Hardin.adj (A i.castSucc) (A i.succ) }

private instance Hardin.pathPredDecidable (n : ℕ) (A : Fin (n + 1) → Hardin.Row) :
    Decidable (∀ i : Fin n, Hardin.adj (A i.castSucc) (A i.succ)) := inferInstance

private instance Hardin.pathFintype (n : ℕ) : Fintype (Hardin.Path n) :=
  Subtype.fintype _

private def Hardin.Start (n : ℕ) (x : Hardin.Row) :=
  { A : Hardin.Path n // A.val 0 = x }

private instance Hardin.startFintype (n : ℕ) (x : Hardin.Row) : Fintype (Hardin.Start n x) :=
  Subtype.fintype _

private def Hardin.count (n : ℕ) (x : Hardin.Row) : ℕ :=
  Fintype.card (Hardin.Start n x)

private def Hardin.neighbors (x : Hardin.Row) :=
  Finset.univ.filter (Hardin.adj x)

private def Hardin.gain (x : Hardin.Row) : ℕ :=
  ∑ y ∈ Hardin.neighbors x, (Hardin.neighbors y).card

private def Hardin.extendEquiv (n : ℕ) (x : Hardin.Row) :
    Hardin.Start (n + 1) x ≃ (y : Hardin.neighbors x) × Hardin.Start n y := by
  refine
    { toFun := fun A => ⟨⟨A.val.val 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
        ⟨⟨Fin.tail A.val.val, ?_⟩, rfl⟩⟩
      invFun := fun p => ⟨⟨Fin.cons x p.2.val.val, ?_⟩, rfl⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := A.val.property 0
    simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, A.property] using h
  · intro i
    have h := A.val.property i.succ
    simpa only [Fin.tail, Fin.succ_castSucc] using h
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one, p.2.property] using
        (Finset.mem_filter.mp p.1.property).2
    · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using p.2.val.property j
  · intro A
    apply Subtype.ext
    apply Subtype.ext
    change Fin.cons x (Fin.tail A.val.val) = A.val.val
    calc
      _ = Fin.cons (A.val.val 0) (Fin.tail A.val.val) :=
        congrArg (fun first => Fin.cons first (Fin.tail A.val.val)) A.property.symm
      _ = _ := Fin.cons_self_tail _
  · intro p
    rcases p with ⟨y, A⟩
    have h := A.property
    dsimp
    aesop

private theorem Hardin.step (n : ℕ) (x : Hardin.Row) :
    Hardin.count (n + 1) x = ∑ y ∈ Hardin.neighbors x, Hardin.count n y := by
  unfold Hardin.count
  rw [Fintype.card_congr (Hardin.extendEquiv n x), Fintype.card_sigma]
  exact Finset.sum_coe_sort (Hardin.neighbors x) (fun y : Hardin.Row => Fintype.card (Hardin.Start n y))

private theorem Hardin.sameDelta {x y : Hardin.Row} (h : Hardin.delta x = Hardin.delta y)
    (n : ℕ) : Hardin.count n x = Hardin.count n y := by
  cases n with
  | succ n =>
    rw [Hardin.step, Hardin.step]
    congr 1
    ext z
    simp only [Hardin.neighbors, Finset.mem_filter, Finset.mem_univ, true_and, Hardin.adj, h]
  | zero =>
    have one (v : Hardin.Row) : Hardin.count 0 v = 1 := by
      let A : Hardin.Start 0 v := ⟨⟨fun _ => v, Fin.elim0⟩, rfl⟩
      let : Unique (Hardin.Start 0 v) :=
        { default := A
          uniq := fun B => by
            apply Subtype.ext
            apply Subtype.ext
            funext i
            fin_cases i
            exact B.property }
      exact Fintype.card_unique
    rw [one x, one y]

private theorem Hardin.two_adj {x y z : Hardin.Row} (hxy : Hardin.adj x y)
    (hyz : Hardin.adj y z) : Hardin.delta x = Hardin.delta z := by
  have hx := (x 0).isLt
  have hx' := (x 1).isLt
  have hz := (z 0).isLt
  have hz' := (z 1).isLt
  simp only [Hardin.adj, Hardin.delta] at *
  omega

private theorem Hardin.doubleStep (n : ℕ) (x : Hardin.Row) :
    Hardin.count (n + 2) x = Hardin.gain x * Hardin.count n x := by
  rw [Hardin.step]
  unfold Hardin.gain
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Hardin.step]
  calc
    _ = ∑ z ∈ Hardin.neighbors y, Hardin.count n x := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Hardin.sameDelta _ n
      exact (Hardin.two_adj (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2).symm
    _ = _ := by simp

private theorem Hardin.gain_values (x : Hardin.Row) :
    Hardin.gain x = 0 ∨ Hardin.gain x = 4 ∨ Hardin.gain x = 6 := by
  revert x
  decide +kernel

private theorem Hardin.zero_gain (x : Hardin.Row) (h : Hardin.gain x = 0) (n : ℕ) :
    Hardin.count (n + 1) x = 0 := by
  have noNeighbors : ∀ x : Hardin.Row, Hardin.gain x = 0 → Hardin.neighbors x = ∅ := by
    decide +kernel
  rw [Hardin.step, noNeighbors x h, Finset.sum_empty]


private theorem Hardin.recur (n : ℕ) (hn : 1 ≤ n) (x : Hardin.Row) :
    (Hardin.count (n + 4) x : ℤ) =
      10 * (Hardin.count (n + 2) x : ℤ) - 24 * (Hardin.count n x : ℤ) := by
  rw [show n + 4 = (n + 2) + 2 by omega, Hardin.doubleStep, Hardin.doubleStep]
  rcases Hardin.gain_values x with h | h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [h, Hardin.zero_gain x h]
  all_goals rw [h]; push_cast; ring

private theorem Hardin.total (n : ℕ) :
    Nat.card (Hardin.Path n) = ∑ x : Hardin.Row, Hardin.count n x := by
  let e : Hardin.Path n ≃ (x : Hardin.Row) × Hardin.Start n x :=
    { toFun := fun A => ⟨A.val 0, ⟨A, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, A, h⟩ => by cases h; rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma]
  rfl


private def Hardin.Grid (n : ℕ) := {grid : Fin (n + 1) × Fin 2 → Fin 5 //
    ∀ (r : Fin n) (c : Fin 1),
      Int.natAbs
        (((grid (r.castSucc, c.castSucc)).val : ℤ) + ((grid (r.succ, c.succ)).val : ℤ) -
          (((grid (r.castSucc, c.succ)).val : ℤ) + ((grid (r.succ, c.castSucc)).val : ℤ))) = 5}

private theorem Hardin.gridCount (n : ℕ) :
    (Nat.card (Hardin.Grid n) : ℤ) = ∑ x : Hardin.Row, (Hardin.count n x : ℤ) := by
  have grid_eq : Nat.card (Hardin.Grid n) = Nat.card (Hardin.Path n) := by
    apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.curry (Fin (n + 1)) (Fin 2) (Fin 5)) ?_)
    intro grid
    unfold Hardin.adj Hardin.delta
    have adj_eq (r : Fin n) :
        ((grid (r.castSucc, 0)).val : ℤ) + (grid (r.succ, 1)).val -
          ((grid (r.castSucc, 1)).val + (grid (r.succ, 0)).val : ℤ) =
        ((grid (r.castSucc, 0)).val : ℤ) - (grid (r.castSucc, 1)).val -
          (((grid (r.succ, 0)).val : ℤ) - (grid (r.succ, 1)).val) := by ring
    constructor
    · intro h r
      have hr := h r 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hr
      rw [adj_eq] at hr
      exact hr
    · intro h r c
      have hc : c = 0 := Subsingleton.elim _ _
      subst c
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one]
      rw [adj_eq]
      exact h r
  rw [grid_eq, Hardin.total, Nat.cast_sum]

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro n hn
  change (Nat.card (Hardin.Grid (n + 4)) : ℤ) =
    10 * (Nat.card (Hardin.Grid (n + 2)) : ℤ) - 24 * (Nat.card (Hardin.Grid n) : ℤ)
  simp only [Hardin.gridCount, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => Hardin.recur n hn x)
