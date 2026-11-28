import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53462 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (807856 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
    ⟨.or, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 5]⟩,
    ⟨.or, [8, 9]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [12, 7]⟩,
    ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [10, 12]⟩,
    ⟨.and, [18, 11]⟩, ⟨.or, [17, 19]⟩], 20⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
