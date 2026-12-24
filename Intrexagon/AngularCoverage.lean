module

public import Intrexagon.AngularWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v r s : ℝ} {D F V W : Set ℝ}
  {A : Pt} {C H : Set Pt}
open Graph

def Reaches (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (D : Set ℝ) (A : Pt) :=
  ∀ i ∈ D, depth J K t i ≠ 0 → proj J K t i = A →
    ∀ V ∈ 𝓝[D] i, proj J K t '' V ∈ 𝓝[C] A

theorem reaches (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (cl : IsClosed D) :
    ∀ᶠ A : C in residual C, Reaches J K t C D A := by
  let H := fun b : BoxCode => proj J K t '' (times b ∩ D)
  have k : ∀ᶠ A : C in residual C, ∀ b, (∀ i ∈ times b, depth J K t i ≠ 0) →
      A.val ∈ H b → H b ∈ 𝓝[C] A.val := by
    refine eventually_countable_forall.mpr fun b => ?_
    by_cases n : ∀ i ∈ times b, depth J K t i ≠ 0
    · have a : ContinuousOn (proj J K t) (times b ∩ D) :=
        fun _ m => (angle_ct (n _ m.1)).continuousWithinAt
      have p : IsCompact (H b) := (isCompact_Icc.inter_right cl).image_of_continuousOn a
      filter_upwards [Generic.persists (p.isClosed.preimage
        (continuous_subtype_val (p := fun A => A ∈ C)))] with A v _ m
      rw [← map_nhds_subtype_val A]
      exact v m
    exact Eventually.of_forall fun _ h => (n h).elim
  filter_upwards [k] with A v i m d e V u
  obtain ⟨W,r,s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp u
  obtain ⟨b,x,y⟩ := inner_box (inter_mem r ((depth_ct J K t).continuousAt.eventually_ne d))
  have z := y.trans interior_subset
  exact mem_of_superset (v b (fun _ t => (z t).2) ⟨i,⟨mem_of_mem_nhds x,m⟩,e⟩)
    (image_mono (fun _ j => s ⟨(z j.1).1,j.2⟩))

def VariesBoth (J : Camera) (K : Knot) (t : ℝ) (C : Set Pt) (A : Pt) :=
  ∀ i, depth J K t i ≠ 0 → proj J K t i = A →
    (∃ᶠ j in 𝓝[<] i, proj J K t j ∈ C ∧ proj J K t j ≠ A) ∧
    (∃ᶠ j in 𝓝[>] i, proj J K t j ∈ C ∧ proj J K t j ≠ A)

theorem Rich.varies (h : Rich J C) (k : IsCompact C) (f : Faithful J) (K : Knot) (t : ℝ) :
    ∀ᶠ A : C in residual C, VariesBoth J K t C A := by
  let F := proj J K t
  let X := fun b : BoxCode => times b ∩ F ⁻¹' C
  have ends : ∀ᶠ A : C in residual C, ∀ b, (∀ i ∈ times b, depth J K t i ≠ 0) →
      ∀ i ∈ X b, F i = A → (∃ l ∈ X b, l < i ∧ F l ≠ A) ∧ (∃ r ∈ X b, i < r ∧ F r ≠ A) := by
    refine eventually_countable_forall.mpr fun b => ?_
    by_cases s : (∀ i ∈ times b, depth J K t i ≠ 0) ∧ (X b).Nonempty
    · have u : ContinuousOn F (times b) :=
        fun _ m => (angle_ct (s.1 _ m)).continuousWithinAt
      have c : IsCompact (X b) :=
        isCompact_Icc.of_isClosed_subset (u.preimage_isClosed_of_isClosed isClosed_Icc k.isClosed)
          inter_subset_left
      obtain ⟨l,q,a⟩ := c.exists_isMinOn s.2 continuous_id.continuousOn
      obtain ⟨r,z,d⟩ := c.exists_isMaxOn s.2 continuous_id.continuousOn
      filter_upwards [h.avoid_point f (F l),h.avoid_point f (F r)] with A x y _ i m e
      exact ⟨⟨l,q,lt_of_le_of_ne (a m) (fun eq => x (by rw [eq,e])),x.symm⟩,
        ⟨r,z,lt_of_le_of_ne (d m) (fun eq => y (by rw [← eq,e])),y.symm⟩⟩
    exact Eventually.of_forall fun _ n i m => (s ⟨n,i,m⟩).elim
  filter_upwards [ends] with A e i n d
  have local_hits (V) (m : V ∈ 𝓝 i) :
      (∃ l ∈ V, (F l ∈ C ∧ F l ≠ A) ∧ l < i) ∧ (∃ r ∈ V, (F r ∈ C ∧ F r ≠ A) ∧ i < r) := by
    obtain ⟨b,x,y⟩ := inner_box (inter_mem m ((depth_ct J K t).continuousAt.eventually_ne n))
    have g := y.trans interior_subset
    obtain ⟨⟨l,u,q,s⟩,⟨r,z,o,v⟩⟩ := e b (fun _ m => (g m).2) i
      ⟨mem_of_mem_nhds x,show proj J K t i ∈ C from d.symm ▸ A.property⟩ d
    exact ⟨⟨l,(g u.1).1,⟨u.2,s⟩,q⟩,⟨r,(g z.1).1,⟨z.2,v⟩,o⟩⟩
  rw [frequently_nhdsWithin_iff,frequently_nhdsWithin_iff]
  exact ⟨frequently_iff.mpr fun m => (local_hits _ m).1,
    frequently_iff.mpr fun m => (local_hits _ m).2⟩

end
end Tame.Angle

end
