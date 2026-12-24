module

public import Intrexagon.JointMiddle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {p t a b c i x y z L l r R : ℝ} {m : Mode} {f g : ℝ → Strip} {P : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def AtEnd (P : Set ℝ) (i : ℝ) : Prop :=
  (∀ᶠ x in 𝓝 i, x ∈ P ↔ x < i) ∨ (∀ᶠ x in 𝓝 i, x ∈ P ↔ i < x)

theorem middle_end (lr : l < r) (m : i ∈ ({l,r} : Set ℝ)) : AtEnd (Ioo l r) i := by
  rcases m with a|a
  · rw [a]
    right
    filter_upwards [Iio_mem_nhds lr] with x h
    exact and_iff_left h
  rw [mem_singleton_iff.mp a]
  left
  filter_upwards [Ioi_mem_nhds lr] with x h
  exact and_iff_right h

theorem outer_end (ll : L < l) (lr : l < r) (rr : r < R) (m : i ∈ ({l,r} : Set ℝ)) :
    AtEnd (wings L l r R) i := by
  rcases m with a|a
  · rw [a]
    left
    filter_upwards [Ioo_mem_nhds ll lr] with x h
    exact ⟨fun e => (e.resolve_right fun u => h.2.asymm u.1).2,fun u => Or.inl ⟨h.1.le,u⟩⟩
  rw [mem_singleton_iff.mp a]
  right
  filter_upwards [Ioo_mem_nhds lr rr] with x h
  exact ⟨fun e => (e.resolve_left fun u => h.1.asymm u.2).1,fun u => Or.inr ⟨u,h.2.le⟩⟩

theorem Facing.left (r : Facing h P i) (b : ∀ᶠ x in 𝓝 i, x ∈ P → x < i) : Left h i := by
  intro a ai
  obtain ⟨x,⟨m,y⟩,u,v⟩ := (r.and_eventually (b.and (Ioi_mem_nhds ai))).exists
  exact ⟨x,⟨v,u m⟩,y⟩

theorem Facing.right (r : Facing h P i) (b : ∀ᶠ x in 𝓝 i, x ∈ P → i < x) : Right h i := by
  intro a ai
  obtain ⟨x,⟨m,y⟩,u,v⟩ := (r.and_eventually (b.and (Iio_mem_nhds ai))).exists
  exact ⟨x,⟨u m,v⟩,y⟩

theorem Facing.sole (f : Facing h P i) (c : Continuous h) (z : h i = 0) (e : AtEnd P i)
    (miss : ∀ᶠ x in 𝓝 i, x ∈ P → h x = 0 → ¬ Plus h x) :
    i ∈ pins h w ∧ ¬ Facing (-h) P i := by
  rcases e with e|e
  · have l := f.left (e.mono fun _ a => a.mp)
    obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (e.and miss)
    have pos (x) (m : x ∈ Ioo a i) : 0 < h x := by
      by_contra! n
      obtain ⟨u,⟨xu,ui⟩,y⟩ := l x m.2
      obtain ⟨q,⟨xq,qu⟩,v,_,p⟩ := left_endpoint (t := w) c xu n y
      have t := sub (show q ∈ Ioo a b from ⟨m.1.trans_le xq,qu.trans (ui.trans ib)⟩)
      exact t.2 (t.1.mpr (qu.trans ui)) v p
    refine ⟨pin_left z ai (fun _ m => (pos _ m).ne'),?_⟩
    intro g
    obtain ⟨x,m,y⟩ := g.left (e.mono fun _ a => a.mp) a ai
    exact (pos _ m).asymm (by simpa using y)
  have r := f.right (e.mono fun _ a => a.mp)
  obtain ⟨a,b,⟨ai,ib⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (e.and miss)
  have pos (x) (m : x ∈ Ioo i b) : 0 < h x := by
    by_contra! n
    obtain ⟨u,⟨iu,ux⟩,y⟩ := r x m.1
    obtain ⟨q,⟨uq,qx⟩,v,_,p⟩ := right_endpoint (t := w) c ux y n
    have t := sub (show q ∈ Ioo a b from ⟨ai.trans (iu.trans uq),qx.trans_lt m.2⟩)
    exact t.2 (t.1.mpr (iu.trans uq)) v p
  refine ⟨pin_right z ib (fun _ m => (pos _ m).ne'),?_⟩
  intro g
  obtain ⟨x,m,y⟩ := g.right (e.mono fun _ a => a.mp) b ib
  exact (pos _ m).asymm (by simpa using y)

theorem Facing.pin (f : Facing (orients s h) P i) (c : Continuous h) (z : h i = 0)
    (e : AtEnd P i) (miss : ∀ᶠ x in 𝓝 i, x ∈ P → h x = 0 → ¬ Plus (orients s h) x) :
    i ∈ pins h w ∧ ¬ Facing (orients (!s) h) P i := by
  rw [orients_not]
  cases s with
  | true => exact f.sole c z e miss
  | false =>
    rw [← pins_neg]
    exact f.sole c.neg (by simp [orients,z]) e (miss.mono fun _ a m b => a m (by simpa [orients] using b))

end
end Tame.Level

end
