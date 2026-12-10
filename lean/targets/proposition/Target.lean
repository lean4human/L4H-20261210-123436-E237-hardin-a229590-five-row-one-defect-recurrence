import Mathlib

abbrev Hardin229590Target.Row (q k : ℕ) := Fin k → Fin q

/-- Row pairs for horizontal and antidiagonal bonds from one column to the next. -/
def Hardin229590Target.between : Finset (Fin 5 × Fin 5) :=
  {(0,0),(1,1),(2,2),(3,3),(4,4),(1,0),(2,1),(3,2),(4,3)}

/-- Count the bonds with equal endpoint colors. -/
def Hardin229590Target.bondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Hardin229590Target.Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def Hardin229590Target.tailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin229590Target.Row q k → List (Hardin229590Target.Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts => Hardin229590Target.bondDefects V r t +
      Hardin229590Target.bondDefects H t t + Hardin229590Target.tailDefects H V t ts

def Hardin229590Target.defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin229590Target.Row q k) → ℕ
  | [] => 0
  | r :: rs => Hardin229590Target.bondDefects H r r +
      Hardin229590Target.tailDefects H V r rs

/-- Each color at a cell has every smaller color occurring at an earlier cell. -/
def Hardin229590Target.Canonical {C : Type*} [LT C] {k : ℕ} (A : C → Fin k) : Prop :=
  ∀ i b, b < A i → ∃ j, j < i ∧ A j = b

/-- Count the canonical five-row arrays with exactly one monochromatic bond. -/
def Hardin229590Target.a (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 5 × Fin n → Fin 3 =>
    @Hardin229590Target.Canonical (Fin 5 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold Hardin229590Target.Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 5 × Fin n → Fin 3 =>
    Hardin229590Target.defects ∅ Hardin229590Target.between
      (List.ofFn fun j i => A (i, j)) = 1 ∧
    (@Hardin229590Target.Canonical (Fin 5 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- OEIS A229590, empirical recurrence for the column index n ≥ 19. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (Hardin229590Target.a (t + 19) : ℤ) =
      32 * (Hardin229590Target.a (t + 18) : ℤ) -
      384 * (Hardin229590Target.a (t + 17) : ℤ) +
      2200 * (Hardin229590Target.a (t + 16) : ℤ) -
      6494 * (Hardin229590Target.a (t + 15) : ℤ) +
      9016 * (Hardin229590Target.a (t + 14) : ℤ) -
      816 * (Hardin229590Target.a (t + 13) : ℤ) -
      14888 * (Hardin229590Target.a (t + 12) : ℤ) +
      18879 * (Hardin229590Target.a (t + 11) : ℤ) -
      5464 * (Hardin229590Target.a (t + 10) : ℤ) -
      7472 * (Hardin229590Target.a (t + 9) : ℤ) +
      8336 * (Hardin229590Target.a (t + 8) : ℤ) -
      3648 * (Hardin229590Target.a (t + 7) : ℤ) +
      768 * (Hardin229590Target.a (t + 6) : ℤ) -
      64 * (Hardin229590Target.a (t + 5) : ℤ)
