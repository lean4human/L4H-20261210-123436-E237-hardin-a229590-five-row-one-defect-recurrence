-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229590.HardinA229590Strip

open D5.S3.Combinatorics.TraceAvoidingArrays
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefectsWide.A229590

private theorem target_bondDefects_eq {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Hardin229590Target.Row q k) :
    Hardin229590Target.bondDefects E r t = DefectTransfer.bondDefects E r t := rfl

private theorem target_tailDefects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : Hardin229590Target.Row q k) (rs : List (Hardin229590Target.Row q k)) :
    Hardin229590Target.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => simp only [Hardin229590Target.tailDefects, DefectTransfer.tailDefects]
  | cons t ts ih =>
    simp only [Hardin229590Target.tailDefects, DefectTransfer.tailDefects,
      target_bondDefects_eq, ih]

private theorem target_defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rs : List (Hardin229590Target.Row q k)) :
    Hardin229590Target.defects H V rs = DefectTransfer.defects H V rs := by
  cases rs <;> simp only [Hardin229590Target.defects, DefectTransfer.defects,
    target_bondDefects_eq, target_tailDefects_eq]

private theorem target_between_eq :
    Hardin229590Target.between = HardinA229590StripData.between := rfl

private theorem target_count_eq (n : ℕ) :
    Hardin229590Target.a n = HardinA229590Strip.a n := by
  unfold Hardin229590Target.a HardinA229590Strip.a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [target_defects_eq,
    target_between_eq, Hardin229590Target.Canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro t
  simpa only [target_count_eq] using HardinA229590Strip.result t
