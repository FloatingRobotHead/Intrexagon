module

public import Intrexagon.BoxBall
public import Intrexagon.SetRoof

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn Metric
noncomputable section
variable {A M C : Set Strip} {p : Strip}

def cap (z : ℝ) := (fun u => (z,u)) '' disk

theorem cap_compact (z) : IsCompact (cap z) :=
  disk_compact.image (continuous_const.prodMk continuous_id)

theorem cap_mem {z : ℝ} : p ∈ cap z ↔ p.1 = z ∧ p.2 ∈ disk := by
  constructor
  · rintro ⟨u,du,rfl⟩
    exact ⟨rfl,du⟩
  · rintro ⟨e,du⟩
    exact ⟨p.2,du,Prod.ext e.symm rfl⟩

theorem cap_exists (z) : (cap z).Nonempty := ⟨(z,0),cap_mem.mpr ⟨rfl,center⟩⟩

structure Layers (A M C : Set Strip) : Prop where
  ca : IsCompact A
  cm : IsCompact M
  cc : IsCompact C
  left : ∀ p ∈ A, |p.1| < 1
  mid : ∀ p ∈ M, ‖p‖ < 1
  right : ∀ p ∈ C, |p.1| < 1
  order : Ordered A M C

theorem Layers.padded (d : Layers A M C) :
    Ordered (A ∪ cap (-1)) M (C ∪ cap 1) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro p (ha|bot) q hm e
    · exact d.order.ab p ha q hm e
    · exact (cap_mem.mp bot).1.le.trans (abs_lt.mp (box_open.mp (d.mid q hm)).1).1.le
  · rintro p hm q (hc|top) e
    · exact d.order.bc p hm q hc e
    · exact (abs_lt.mp (box_open.mp (d.mid p hm)).1).2.le.trans (cap_mem.mp top).1.ge
  · rintro p (ha|bot) q (hc|top) e
    · exact d.order.ac p ha q hc e
    · exact (abs_lt.mp (d.left p ha)).2.le.trans (cap_mem.mp top).1.ge
    · exact (cap_mem.mp bot).1.le.trans (abs_lt.mp (d.right q hc)).1.le
    · rw [(cap_mem.mp bot).1,(cap_mem.mp top).1]
      norm_num
  · apply disjoint_left.mpr
    rintro p (ha|bot) (hc|top)
    · exact disjoint_left.mp d.order.gap ha hc
    · exact (abs_lt.mp (d.left p ha)).2.ne (cap_mem.mp top).1
    · exact (abs_lt.mp (d.right p hc)).1.ne' (cap_mem.mp bot).1
    · linarith [(cap_mem.mp bot).1,(cap_mem.mp top).1]

structure Encloses {E : Type*} [NormedAddCommGroup E] (A M C : Set Strip) (H : Strip ≃ₜ E) : Prop where
  size : ∀ p, ‖H p‖ ≤ 1 → ‖p‖ ≤ 1
  closed : ∀ p ∈ M, ‖H p‖ ≤ 1
  open_mid : ∀ p ∈ M, p ∉ A ∪ C → ‖H p‖ < 1
  outside : ∀ p ∈ A ∪ C, p ∉ M → 1 < ‖H p‖
  boundary : ∀ p ∈ A ∪ C, 1 ≤ ‖H p‖

theorem Layers.cube (d : Layers A M C) :
    ∃ H : Strip ≃ₜ Strip, PL.Made H ∧ Encloses A M C H := by
  let X := A ∪ cap (-1)
  let Y := C ∪ cap 1
  obtain ⟨r,s,cr,cs,lo,hi,lt⟩ := d.padded.roofs (d.ca.union (cap_compact _)) d.cm
    (d.cc.union (cap_compact _)) ((cap_exists _).mono subset_union_right)
    ((cap_exists _).mono subset_union_right) disk_compact
  obtain ⟨H,approx,h⟩ := cube_between cr cs lt
  have hor (p : Strip) (hp : p ∈ M) : |p.1| < 1 := (box_open.mp (d.mid p hp)).1
  have left (p : Strip) (ha : p ∈ A) : p ∈ X := Or.inl ha
  have right (p : Strip) (hc : p ∈ C) : p ∈ Y := Or.inl hc
  refine ⟨H,approx,?_,?_,?_,?_,?_⟩
  · intro p inn
    obtain ⟨hp,pr,ps⟩ := (h p).2.mp inn
    have b : ((-1:ℝ),p.2) ∈ X := Or.inr (cap_mem.mpr ⟨rfl,hp⟩)
    have t : ((1:ℝ),p.2) ∈ Y := Or.inr (cap_mem.mpr ⟨rfl,hp⟩)
    exact box_closed.mpr ⟨abs_le.mpr ⟨(lo.1 _ b).1.trans pr,ps.trans (hi.2 _ t).1⟩,hp⟩
  · intro p hm
    exact (h p).2.mpr ⟨disk_mem.mpr (box_open.mp (d.mid p hm)).2.le,
      (lo.2 _ (Or.inl hm)).1,(hi.1 _ (Or.inr hm)).1⟩
  · intro p hm outside
    have nx : p ∉ X := by
      rintro (ha|bot)
      · exact outside (Or.inl ha)
      · exact (abs_lt.mp (hor p hm)).1.ne' (cap_mem.mp bot).1
    have ny : p ∉ Y := by
      rintro (hc|top)
      · exact outside (Or.inr hc)
      · exact (abs_lt.mp (hor p hm)).2.ne (cap_mem.mp top).1
    exact (h p).1.mpr ⟨(box_open.mp (d.mid p hm)).2,lo.lt_right (Or.inl hm) nx,
      hi.lt_left (Or.inr hm) ny⟩
  · intro p hp nm
    apply lt_of_not_ge
    intro inn
    obtain ⟨_,pr,ps⟩ := (h p).2.mp inn
    rcases hp with ha|hc
    · have nx := disjoint_left.mp d.padded.gap (left _ ha)
      exact (lo.lt_left (left _ ha) (fun m => m.elim nm nx)).not_ge pr
    · have ny := disjoint_left.mp d.padded.gap.symm (right _ hc)
      exact (hi.lt_right (right _ hc) (fun m => m.elim ny nm)).not_ge ps
  · intro p hp
    apply le_of_not_gt
    intro inn
    obtain ⟨_,pr,ps⟩ := (h p).1.mp inn
    rcases hp with ha|hc
    · exact pr.not_ge (lo.1 p (left _ ha)).1
    · exact ps.not_ge (hi.2 p (right _ hc)).1

end
end Tame.Stack

end
