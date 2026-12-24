module

public import Intrexagon.ContactPatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

open Chord Tame.Placed Support Level
variable {A b C e p t i j : ℝ} {D : Set ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot}
variable {H : Z ≃ₜ Z} {U T : Set Z} {m : ℝ}

theorem can_of_windows {Y V : Set ℝ} (c : ContinuousOn f D)
    (cy : IsCompact Y) (sy : Y ⊆ D) (ny : Y ∈ 𝓝[D] b) (h : b ∈ D)
    (cv : IsCompact V) (sv : V ⊆ D) (nv : V ∈ 𝓝[D] i) (k : i ∈ D)
    (ne : i ≠ b) (eq : (f i).2 = (f b).2)
    (q : Graph.Thin T) (z : 0 ≤ m)
    (patch : ∀ s ∈ Y, ∀ t ∈ V, Missing f H m s t ∧
      ((f s).2 = (f t).2 → (f s).2 ∈ T)) :
    ∃ B ∈ 𝓝 i, CanEject f D B b (f b).2 := by
  have center : (f b).2 ∈ Tip.shadow f Y := ⟨b,mem_of_mem_nhdsWithin h ny,rfl⟩
  have outer : (f b).2 ∈ Tip.shadow f V := ⟨i,mem_of_mem_nhdsWithin k nv,eq⟩
  have cone : Cone (H '' Tip.shadow f Y) (H '' Tip.shadow f V) m := by
    rintro _ ⟨_,⟨s,a,rfl⟩,rfl⟩ _ ⟨_,⟨t,w,rfl⟩,rfl⟩
    exact (patch _ a _ w).1
  have ca : IsCompact (Tip.shadow f Y) := cy.image_of_continuousOn (c.snd.mono sy)
  have cb : IsCompact (Tip.shadow f V) := cv.image_of_continuousOn (c.snd.mono sv)
  obtain ⟨g,r⟩ := cone.tight z (lt_add_one _) (ca.image H.continuous) (cb.image H.continuous)
    ⟨_,mem_image_of_mem _ center⟩ ⟨_,mem_image_of_mem _ outer⟩
  obtain ⟨G,U,w⟩ := wall r
  have inc : Tip.shadow f Y ⊆ closure U := by
    rw [w.front.co]
    exact fun _ a => disjoint_left.mp w.front.safe a
  obtain ⟨O,o,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp nv
  have n : interior O ∩ ({b} : Set ℝ)ᶜ ∈ 𝓝 i :=
    inter_mem (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr o))
      (isClosed_singleton.isOpen_compl.mem_nhds ne)
  obtain ⟨ρ,l,d⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
  refine ⟨closedBall i ρ,closedBall_mem_nhds _ l,isClosed_closedBall,U,T,
    (w.back.edge _ outer (inc center)).1,q,fun a => (d a).2 rfl,?_,?_⟩
  · filter_upwards [ny] with t v using inc ⟨t,v,rfl⟩
  intro s _ v
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds (d v).1),self_mem_nhdsWithin]
    with t a y
  have mt : t ∈ V := sub ⟨interior_subset a,y⟩
  have vt : (f t).2 ∈ Tip.shadow f V := ⟨t,mt,rfl⟩
  refine ⟨disjoint_left.mp w.back.safe vt,?_⟩
  intro m
  obtain ⟨s,ms,e⟩ := (w.back.edge _ vt m).2.1
  exact e ▸ (patch s ms t mt).2 e

theorem can_weak (l : A < C) (c : ContinuousOn f (Icc A C))
    (h : b ∈ Icc A C) (k : i ∈ Icc A C) (ne : i ≠ b)
    (eq : (f i).2 = (f b).2) (q : Graph.SparsePlane J K p)
    (a : OrdinaryContact J K p f (Icc A C) i b) :
    ∃ B ∈ 𝓝 i, CanEject f (Icc A C) B b (f b).2 := by
  obtain ⟨H,m,z,e⟩ := a.patch
  rw [nhdsWithin_prod_eq] at e
  obtain ⟨S,s,T,t,v⟩ := mem_prod_iff.mp e
  obtain ⟨x,y,_,d,w,g⟩ := Tip.window l h (eventually_mem_set.mpr s)
  obtain ⟨x',y',_,d',w',g'⟩ := Tip.window l k (eventually_mem_set.mpr t)
  exact can_of_windows (H := H) c isCompact_Icc d w h isCompact_Icc d' w' k ne eq q z
    (fun i r j n => v (show (i,j) ∈ S ×ˢ T from ⟨g i r,g' j n⟩))

end
end Tame.Clear

end
