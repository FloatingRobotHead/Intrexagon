module

public import Intrexagon.PlanarTip
public import Intrexagon.SquareEscape

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

open Engulf
variable {X E D : Set Z} {u : Z} {d : ℝ}

theorem SoleTip.compact (t : SoleTip X u) : IsCompact X := by
  obtain ⟨g,x,b,y,_,_,c,rfl,_⟩ := t
  exact isCompact_Icc.image_of_continuousOn c

theorem SoleTip.connected (t : SoleTip X u) : IsPreconnected X := by
  obtain ⟨g,x,b,y,_,_,c,rfl,_⟩ := t
  exact isPreconnected_Icc.image _ c

theorem SoleTip.mem (t : SoleTip X u) : u ∈ X := by
  obtain ⟨g,x,b,y,lt,e,_,rfl,gb,_⟩ := t
  exact ⟨b,e.elim (fun z => z ▸ left_mem_Icc.mpr lt.le)
    (fun z => z ▸ right_mem_Icc.mpr lt.le),gb⟩

theorem SoleTip.tail (t : SoleTip X u) (o : D ∈ 𝓝 u) :
    ∃ w > 0, ∃ S, IsPathConnected S ∧ S ⊆ X ∧ S ⊆ D \ {u} ∧
      ∀ v ∈ X, dist v u < w → v ≠ u → v ∈ S := by
  obtain ⟨g,x,b,y,lt,e,c,rfl,gb,z⟩ := t
  have mb : b ∈ Icc x y := by rcases e with rfl|rfl <;> exact ⟨by linarith,by linarith⟩
  have a : ∀ᶠ i in 𝓝[Icc x y] b, g i ∈ D :=
    (c b mb).eventually (eventually_mem_set.mpr (gb.symm ▸ o))
  obtain ⟨l,r,lr,sub,m,w⟩ := window lt mb a
  have b0 := mem_of_mem_nhdsWithin mb m
  have pc : IsPathConnected (Icc l r \ {b}) := by
    rcases e with rfl|rfl
    · have h := b0.1.antisymm (sub (left_mem_Icc.mpr lr.le)).1
      rw [← h,Icc_sdiff_left]
      exact (convex_Ioc l r).isPathConnected (nonempty_Ioc.mpr lr)
    have h := b0.2.antisymm (sub (right_mem_Icc.mpr lr.le)).2
    rw [h,Icc_sdiff_right]
    exact (convex_Ico l r).isPathConnected (nonempty_Ico.mpr lr)
  obtain ⟨ρ,pos,q⟩ := localize (v := u) (p := fun j => j ∈ Icc l r)
    isCompact_Icc c (fun i mi a => by rw [z i mi a]; exact m)
  refine ⟨ρ,pos,_,pc.image' (c.mono (sdiff_subset.trans sub)),image_mono (sdiff_subset.trans sub),?_,?_⟩
  · rintro _ ⟨i,⟨mi,ne⟩,rfl⟩
    exact ⟨w i mi,fun h => ne (z i (sub mi) h)⟩
  rintro _ ⟨i,mi,rfl⟩ l n
  exact ⟨i,⟨q i mi l,fun e => n ((congrArg g (show i = b from e)).trans gb)⟩,rfl⟩

theorem SoleTip.gate (t : SoleTip X u) (meet : E ∩ X ⊆ {u}) (pd : 0 < d) :
    ∃ r ∈ Ioo 0 d, ∃ p ∈ X ∩ sphere u r, p ∉ E ∪ (ball u d)ᶜ ∧
      X ∩ sphere u r ⊆ pathComponentIn (E ∪ (ball u d)ᶜ)ᶜ p := by
  obtain ⟨w,pw,S,c,a,b,k⟩ := t.tail (ball_mem_nhds u pd)
  obtain ⟨v,m⟩ := c.nonempty
  have n : v ≠ u := (b m).2
  obtain ⟨r,pr,l⟩ := exists_between (lt_min (lt_min pd pw) (dist_pos.mpr n))
  obtain ⟨p,z,h⟩ := t.connected.intermediate_value t.mem (a m)
    (continuous_id.dist (continuous_const (y := u))).continuousOn
    (show r ∈ Icc (dist u u) (dist v u) from ⟨by rw [dist_self]; exact pr.le,(lt_min_iff.mp l).2.le⟩)
  have y : dist p u = r := h
  have sub : X ∩ sphere u r ⊆ S := fun x mx =>
    k x mx.1 ((mem_sphere.mp mx.2).trans_lt ((lt_min_iff.mp (lt_min_iff.mp l).1).2))
      (dist_pos.mp (pr.trans_eq (mem_sphere.mp mx.2).symm))
  have inc : S ⊆ (E ∪ (ball u d)ᶜ)ᶜ := by
    intro x mx
    rintro (e|q)
    · exact (b mx).2 (meet ⟨e,a mx⟩)
    exact q (b mx).1
  have p0 : p ∈ X ∩ sphere u r := ⟨z,y⟩
  exact ⟨r,⟨pr,(lt_min_iff.mp (lt_min_iff.mp l).1).1⟩,p,p0,inc (sub p0),
    sub.trans (c.subset_pathComponentIn (sub p0) inc)⟩

end
end Tame.Tip

end
