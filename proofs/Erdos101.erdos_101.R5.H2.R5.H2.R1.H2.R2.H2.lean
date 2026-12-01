import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2

/-!
Proof of `Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R2.H2`:
each four-point line through `p ∈ V` has 3 companion points and is uniquely determined by them.
-/

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R5

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2.H2 := by
  intro V p hp
  dsimp only
  set Ls := (four_lines_finite V).toFinset.filter (fun L => p ∈ L)
  set companions := fun L : AffineSubspace ℝ ℝ² => (V.filter (fun x => x ∈ L)).erase p
  have hcard : ∀ L ∈ Ls, (companions L).card = 3 := by
    intro L hL
    have hL' : L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
      (four_lines_finite V).mem_toFinset.mp (Finset.mem_filter.mp hL).1
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have hp_mem : p ∈ V.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    rw [Finset.card_erase_of_mem hp_mem, four_points hL']
  refine ⟨?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro L₁ hL₁ L₂ hL₂ heq
    have hne : (companions L₁).Nonempty := Finset.card_pos.mp (by rw [hcard L₁ hL₁]; omega)
    obtain ⟨q, hq₁⟩ := hne
    have hq₂ : q ∈ companions L₂ := heq ▸ hq₁
    have hqp : q ≠ p := (Finset.mem_erase.mp hq₁).1
    have hqL₁ : q ∈ L₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₁).2).2
    have hqL₂ : q ∈ L₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hq₂).2).2
    have hpL₁ : p ∈ L₁ := (Finset.mem_filter.mp hL₁).2
    have hpL₂ : p ∈ L₂ := (Finset.mem_filter.mp hL₂).2
    have hL₁' : L₁ ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
      (four_lines_finite V).mem_toFinset.mp (Finset.mem_filter.mp hL₁).1
    have hL₂' : L₂ ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
      (four_lines_finite V).mem_toFinset.mp (Finset.mem_filter.mp hL₂).1
    rw [← line_through hL₁' hpL₁ hqL₁ hqp.symm, line_through hL₂' hpL₂ hqL₂ hqp.symm]
  · intro T hT
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hT
    exact hcard L hL
