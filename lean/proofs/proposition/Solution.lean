import Target
import Mathlib.Tactic

open Set

private def square (i : Fin 4) : CTPoint :=
  if i = 0 then (0, 0) else if i = 1 then (2, 0) else if i = 2 then (2, 2) else (0, 2)

private def centre : CTPoint := (1, 1)

private def HasDiagonal (S : Set (Fin 4)) : Prop :=
  (0 ∈ S ∧ 2 ∈ S) ∨ (1 ∈ S ∧ 3 ∈ S)

private theorem square_general : ctGeneral square := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [square, Prod.mk.injEq]
  · intro i j k hij hjk hki
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [square, ctDet] at *

private theorem centre_of_diagonal {S : Set (Fin 4)} (h : HasDiagonal S) :
    centre ∈ ctArea square S := by
  rcases h with ⟨h0,h2⟩ | ⟨h1,h3⟩
  · have h := (convex_convexHull ℝ (square '' S)).midpoint_mem
      (subset_convexHull ℝ _ (mem_image_of_mem square h0))
      (subset_convexHull ℝ _ (mem_image_of_mem square h2))
    have hmid : midpoint ℝ (square 0) (square 2) = centre := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      ext <;> norm_num [centre, square, Prod.smul_mk]
    exact hmid ▸ h
  · have h := (convex_convexHull ℝ (square '' S)).midpoint_mem
      (subset_convexHull ℝ _ (mem_image_of_mem square h1))
      (subset_convexHull ℝ _ (mem_image_of_mem square h3))
    have hmid : midpoint ℝ (square 1) (square 3) = centre := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      ext <;> norm_num [centre, square, Prod.smul_mk]
    exact hmid ▸ h

private theorem centre_excludes_constant_coordinate
    {S : Set (Fin 4)} (h : centre ∈ ctArea square S) (l : CTPoint →ₗ[ℝ] ℝ) (c : ℝ)
    (hc : l centre ≠ c) (hconstant : ∀ i ∈ S, l (square i) = c) : False := by
  have hconvex : Convex ℝ {x | l x = c} := by
    intro x hx y hy a b ha hb hab
    change l x = c at hx
    change l y = c at hy
    change l (a • x + b • y) = c
    simp only [map_add, map_smul, smul_eq_mul, hx, hy]
    rw [← add_mul, hab, one_mul]
  have hsub : square '' S ⊆ {x | l x = c} := by
    rintro _ ⟨i, hi, rfl⟩
    exact hconstant i hi
  exact hc (convexHull_min hsub hconvex h)

private theorem diagonal_of_centre {S : Set (Fin 4)} (h : centre ∈ ctArea square S) :
    HasDiagonal S := by
  have hx0 : 0 ∈ S ∨ 3 ∈ S := by
    by_contra! hmiss
    apply centre_excludes_constant_coordinate h (LinearMap.fst ℝ ℝ ℝ) 2 (by norm_num [centre])
    intro i hi
    fin_cases i <;> norm_num [square] at hi ⊢
    · exact (hmiss.1 hi).elim
    · exact (hmiss.2 hi).elim
  have hx2 : 1 ∈ S ∨ 2 ∈ S := by
    by_contra! hmiss
    apply centre_excludes_constant_coordinate h (LinearMap.fst ℝ ℝ ℝ) 0 (by norm_num [centre])
    intro i hi
    fin_cases i <;> norm_num [square] at hi ⊢
    · exact (hmiss.1 hi).elim
    · exact (hmiss.2 hi).elim
  have hy0 : 0 ∈ S ∨ 1 ∈ S := by
    by_contra! hmiss
    apply centre_excludes_constant_coordinate h (LinearMap.snd ℝ ℝ ℝ) 2 (by norm_num [centre])
    intro i hi
    fin_cases i <;> norm_num [square] at hi ⊢
    · exact (hmiss.1 hi).elim
    · exact (hmiss.2 hi).elim
  have hy2 : 2 ∈ S ∨ 3 ∈ S := by
    by_contra! hmiss
    apply centre_excludes_constant_coordinate h (LinearMap.snd ℝ ℝ ℝ) 0 (by norm_num [centre])
    intro i hi
    fin_cases i <;> norm_num [square] at hi ⊢
    · exact (hmiss.1 hi).elim
    · exact (hmiss.2 hi).elim
  unfold HasDiagonal
  tauto

private theorem centre_of_triangle {a b c : Fin 4}
    (h : ctDet (square a) (square b) (square c) ≠ 0) :
    centre ∈ ctArea square {a,b,c} := by
  apply centre_of_diagonal
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [square, ctDet, HasDiagonal] at *

private theorem triangle_ncard {I : Type} {p : I → CTPoint} {S : Set I}
    (h : ∃ a b c, S = {a,b,c} ∧ ctDet (p a) (p b) (p c) ≠ 0) : S.ncard = 3 := by
  obtain ⟨a,b,c,rfl,hdet⟩ := h
  have hab : a ≠ b := by
    rintro rfl
    exact hdet (by simp [ctDet])
  have hac : a ≠ c := by
    rintro rfl
    exact hdet (by simp [ctDet])
  have hbc : b ≠ c := by
    rintro rfl
    exact hdet (by unfold ctDet; ring)
  rw [Set.ncard_insert_of_notMem (by simp [hab,hac]), Set.ncard_pair hbc]

private theorem area_relabel (g : Fin 4 ≃ Fin 4) (S : Set (Fin 4)) :
    ctArea (square ∘ g) S = ctArea square (g '' S) := by
  simp [ctArea, Set.image_image]

private theorem centre_of_mesh_face {g : Fin 4 ≃ Fin 4} {T : Set (Set (Fin 4))}
    (hm : ctMesh (square ∘ g) (convexHull ℝ (Set.range (square ∘ g))) T)
    {S : Set (Fin 4)} (hS : S ∈ T) : centre ∈ ctArea (square ∘ g) S := by
  rw [area_relabel]
  obtain ⟨a,b,c,rfl,hdet⟩ := hm.2.1 S hS
  simpa only [Set.image_insert_eq, Set.image_singleton] using centre_of_triangle hdet

private def swapAdjacent : Fin 4 ≃ Fin 4 := Equiv.swap 0 1

private theorem diagonal_of_relabelled_centre {S : Set (Fin 4)}
    (h : centre ∈ ctArea (square ∘ swapAdjacent) S) :
    (1 ∈ S ∧ 2 ∈ S) ∨ (0 ∈ S ∧ 3 ∈ S) := by
  rw [area_relabel] at h
  have hdiagonal := diagonal_of_centre h
  have from_image {i : Fin 4} (hi : i ∈ swapAdjacent '' S) : swapAdjacent.symm i ∈ S := by
    obtain ⟨j,hj,rfl⟩ := hi
    simpa using hj
  obtain ⟨h0,h2⟩ | ⟨h1,h3⟩ := hdiagonal
  · exact Or.inl ⟨by simpa [swapAdjacent] using from_image h0,
      by simpa [swapAdjacent, Equiv.swap_apply_of_ne_of_ne] using from_image h2⟩
  · exact Or.inr ⟨by simpa [swapAdjacent] using from_image h1,
      by simpa [swapAdjacent, Equiv.swap_apply_of_ne_of_ne] using from_image h3⟩

private theorem triple_card_le {a b c : Fin 4} {S : Set (Fin 4)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : 3 ≤ S.ncard := by
  have hsub : ({a,b,c} : Set (Fin 4)) ⊆ S := by
    intro i hi
    simp only [mem_insert_iff, mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl
    exacts [ha, hb, hc]
  have h := Set.ncard_le_ncard hsub
  rwa [Set.ncard_insert_of_notMem (by simp [hab,hac]), Set.ncard_pair hbc] at h

private theorem square_obstruction : ¬ ctCompatible square (square ∘ swapAdjacent) := by
  rintro ⟨T,hp,hq⟩
  obtain ⟨S,hS,_⟩ := hp.2.2.1 0
  have hS3 := triangle_ncard (hp.2.1 S hS)
  have hSne : S ≠ univ := by
    intro heq
    rw [heq, Set.ncard_univ] at hS3
    norm_num at hS3
  obtain ⟨i,_,hi⟩ := (Set.ssubset_iff_exists.mp (ssubset_univ_iff.mpr hSne)).2
  obtain ⟨U,hU,hiU⟩ := hp.2.2.1 i
  have hU3 := triangle_ncard (hp.2.1 U hU)
  have hI : (S ∩ U).ncard < 3 := by
    rw [← hS3]
    apply Set.ncard_lt_ncard (ht := S.toFinite)
    refine ssubset_of_subset_of_ne inter_subset_left ?_
    intro heq
    have hsub : S ⊆ U := heq ▸ inter_subset_right
    have heq' := Set.eq_of_subset_of_ncard_le hsub (hU3.trans hS3.symm).le
    exact hi (heq' ▸ hiU)
  have hp' : ctMesh (square ∘ Equiv.refl _) (convexHull ℝ (Set.range (square ∘ Equiv.refl _))) T := hp
  have hcS : centre ∈ ctArea square S := centre_of_mesh_face hp' hS
  have hcU : centre ∈ ctArea square U := centre_of_mesh_face hp' hU
  have hcI : centre ∈ ctArea square (S ∩ U) := by
    rw [← hp.2.2.2.2 S hS U hU]
    exact ⟨hcS,hcU⟩
  have hdI : centre ∈ ctArea (square ∘ swapAdjacent) (S ∩ U) := by
    rw [← hq.2.2.2.2 S hS U hU]
    exact ⟨centre_of_mesh_face hq hS,centre_of_mesh_face hq hU⟩
  have hc := diagonal_of_centre hcI
  have hd := diagonal_of_relabelled_centre hdI
  rcases hc with ⟨h0,h2⟩ | ⟨h1,h3⟩ <;> rcases hd with ⟨h1',h2'⟩ | ⟨h0',h3'⟩
  · exact hI.not_ge (triple_card_le (by decide) (by decide) (by decide) h0 h1' h2)
  · exact hI.not_ge (triple_card_le (by decide) (by decide) (by decide) h0 h2 h3')
  · exact hI.not_ge (triple_card_le (by decide) (by decide) (by decide) h1 h2' h3)
  · exact hI.not_ge (triple_card_le (by decide) (by decide) (by decide) h0' h1 h3)

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨4, square, square, swapAdjacent, by decide, square_general, square_general, rfl,
    square_obstruction⟩
