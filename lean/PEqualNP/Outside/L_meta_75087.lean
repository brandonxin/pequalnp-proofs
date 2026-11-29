import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_75087 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33004769 (5 * i.val + j.val)) C) := by

  let C : PEqualNP.CircuitLowerBounds.Circuit := {
    gates := [
      ⟨.not, [3]⟩,
      ⟨.and, [8, 10]⟩,
      ⟨.or, [0, 9]⟩,
      ⟨.or, [11, 12]⟩,
      ⟨.not, [13]⟩,
      ⟨.or, [4, 5]⟩,
      ⟨.or, [14, 15]⟩]
    output := 16 }
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, C]
  · intro j hj i hi
    change j < 7 at hj
    interval_cases j <;>
      simp [PEqualNP.MetaComplexity.NestedCover.gateAt, C] at hi <;> omega
  · decide
  · decide
