module

public import Intrexagon.PolyProject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Poly
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Brown NormedSpace
noncomputable section

def FaceList (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ∃ A : Set (X →ₗ[ℝ] ℝ), A.Finite ∧ (∀ a ∈ A, ∀ x, a x ≤ ‖x‖) ∧
    ∀ x, ∃ a ∈ A, a x = ‖x‖

theorem real_faces : FaceList ℝ := by
  refine ⟨{LinearMap.id,-LinearMap.id},by simp,?_,?_⟩
  · rintro _ (rfl|h) x
    · exact le_abs_self x
    rw [Set.mem_singleton_iff] at h
    subst_vars
    exact neg_le_abs _
  intro x
  rcases abs_choice x with h|h
  · exact ⟨_,mem_insert _ _,h.symm⟩
  exact ⟨_,mem_insert_of_mem _ (mem_singleton _),h.symm⟩

theorem FaceList.prod {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (p : FaceList X) (q : FaceList Y) :
    FaceList (X × Y) := by
  obtain ⟨A,a,h,k⟩ := p
  obtain ⟨B,b,j,l⟩ := q
  let F (f : X →ₗ[ℝ] ℝ) := f.comp (LinearMap.fst ℝ X Y)
  let G (f : Y →ₗ[ℝ] ℝ) := f.comp (LinearMap.snd ℝ X Y)
  refine ⟨F '' A ∪ G '' B,(a.image _).union (b.image _),?_,?_⟩
  · rintro _ (⟨f,t,rfl⟩|⟨g,t,rfl⟩) x
    · exact (h f t x.1).trans (norm_fst_le x)
    exact (j g t x.2).trans (norm_snd_le x)
  intro x
  rw [Prod.norm_def]
  rcases max_choice ‖x.1‖ ‖x.2‖ with e|e
  · obtain ⟨f,t,v⟩ := k x.1
    exact ⟨F f,Or.inl (mem_image_of_mem F t),v.trans e.symm⟩
  obtain ⟨g,t,v⟩ := l x.2
  exact ⟨G g,Or.inr (mem_image_of_mem G t),v.trans e.symm⟩

theorem cube_faces : FaceList R3 := real_faces.prod (real_faces.prod real_faces)

theorem project_polygon {S : Set R3} (p : Polygonal S) (m : 0 ∉ S) :
    Polygonal (NormedSpace.normalize '' S) := by
  obtain ⟨A,a,b,w⟩ := cube_faces
  have := a.fintype
  obtain ⟨ι,fin,x,y,rfl⟩ := p
  rw [image_iUnion]
  apply Polygonal.iUnion
  intro i
  have e : segment ℝ (x i) (y i) = ⋃ j : A, segment ℝ (x i) (y i) ∩ normFace j.val := by
    apply Subset.antisymm _ (iUnion_subset fun _ => inter_subset_left)
    intro z t
    obtain ⟨L,k,l⟩ := w z
    exact mem_iUnion.mpr ⟨⟨L,k⟩,t,l.ge⟩
  rw [e,image_iUnion]
  exact Polygonal.iUnion _ fun j => face_project j.val (b _ j.property)
    (fun h => m (mem_iUnion.mpr ⟨i,h⟩))

end
end Tame.Poly

end
