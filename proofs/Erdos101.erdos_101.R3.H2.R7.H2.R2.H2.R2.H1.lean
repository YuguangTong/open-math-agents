import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2

/-!
Proof of `Erdos101.erdos_101.R3.H2.R7.H2.R2.H2.R2.H1`:
any four-point line containing two distinct points of `W` whose private secant anchor pairs
share an anchor `u ∈ B` is uniquely determined by the triple `(u, v, w) ∈ B × B × B`,
giving at most `|B|^3` such lines.
-/

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2 (four_lines_finite line_through)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2_H2_R2.H1 := by
  intro B W a b hpriv
  let f : (ℝ² × ℝ²) × ℝ² → AffineSubspace ℝ ℝ² := fun ⟨⟨u, v⟩, w⟩ =>
    if h1 : ∃ p, W.filter (fun x => x ∈ line[ℝ, u, v]) = {p} then
      if h2 : ∃ q, W.filter (fun x => x ∈ line[ℝ, u, w]) = {q} then
        line[ℝ, Classical.choose h1, Classical.choose h2]
      else ⊥
    else ⊥
  have hsub :
      (((four_lines_finite W).toFinset).filter fun l =>
        ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
          ¬ Disjoint ({a p, b p} : Finset ℝ²) {a q, b q}) ⊆
      ((B ×ˢ B) ×ˢ B).image f := by
    intro l hl
    obtain ⟨hlW, p, hpW, q, hqW, hpq, hpl, hql, hnd⟩ := Finset.mem_filter.mp hl
    have hl' : l ∈ linesWithPointsFor 4 (W : Set ℝ²) :=
      (four_lines_finite W).mem_toFinset.mp hlW
    obtain ⟨u, hup, huq⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨hapB, hbpB, _, hfp⟩ := hpriv p hpW
    obtain ⟨haqB, hbqB, _, hfq⟩ := hpriv q hqW
    let v : ℝ² := if u = a p then b p else a p
    let w : ℝ² := if u = a q then b q else a q
    have huB : u ∈ B := by
      rcases Finset.mem_insert.mp hup with rfl | h
      · exact hapB
      · rw [Finset.mem_singleton.mp h]; exact hbpB
    have hvB : v ∈ B := by
      dsimp only [v]; split_ifs <;> assumption
    have hwB : w ∈ B := by
      dsimp only [w]; split_ifs <;> assumption
    have huv : line[ℝ, u, v] = line[ℝ, a p, b p] := by
      dsimp only [v]
      rcases Finset.mem_insert.mp hup with rfl | h
      · simp
      · have hub : u = b p := Finset.mem_singleton.mp h
        split_ifs with heq
        · rw [heq]
        · rw [hub, Set.pair_comm]
    have huw : line[ℝ, u, w] = line[ℝ, a q, b q] := by
      dsimp only [w]
      rcases Finset.mem_insert.mp huq with rfl | h
      · simp
      · have hub : u = b q := Finset.mem_singleton.mp h
        split_ifs with heq
        · rw [heq]
        · rw [hub, Set.pair_comm]
    have h1 : ∃ x, W.filter (fun y => y ∈ line[ℝ, u, v]) = {x} := ⟨p, by rw [huv]; exact hfp⟩
    have h2 : ∃ y, W.filter (fun z => z ∈ line[ℝ, u, w]) = {y} := ⟨q, by rw [huw]; exact hfq⟩
    have hc1 : Classical.choose h1 = p :=
      Finset.singleton_injective ((Classical.choose_spec h1).symm.trans (by rw [huv]; exact hfp))
    have hc2 : Classical.choose h2 = q :=
      Finset.singleton_injective ((Classical.choose_spec h2).symm.trans (by rw [huw]; exact hfq))
    refine Finset.mem_image.mpr ⟨((u, v), w), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨huB, hvB⟩, hwB⟩
    · dsimp only [f]
      rw [dif_pos h1, dif_pos h2, hc1, hc2]
      exact line_through hl' hpl hql hpq
  calc
    (((four_lines_finite W).toFinset).filter fun l =>
        ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ p ∈ l ∧ q ∈ l ∧
          ¬ Disjoint ({a p, b p} : Finset ℝ²) {a q, b q}).card
      ≤ (((B ×ˢ B) ×ˢ B).image f).card := Finset.card_le_card hsub
    _ ≤ ((B ×ˢ B) ×ˢ B).card := Finset.card_image_le
    _ = B.card ^ 3 := by
        simp only [Finset.card_product]
        ring
