module

public import Intrexagon.HalfRoof

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn PL
noncomputable section

def reflect (p : Strip) : Strip := (-p.1,p.2)

theorem mem_reflected {p : Strip} {S : Set Strip} :
    reflect p ∈ reflect '' S ↔ p ∈ S := by
  have inv : Function.Involutive reflect := by
    intro t
    simp [reflect]
  exact inv.injective.mem_set_image

theorem reflect_norm (p : Strip) : ‖reflect p‖ = ‖p‖ := by
  change max ‖-p.1‖ ‖p.2‖ = max ‖p.1‖ ‖p.2‖
  rw [norm_neg]

variable {M O N P : Set Strip}

theorem joined (lo : HalfOrder M O) (hi : HalfOrder (reflect '' N) (reflect '' P)) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ Encloses O (M ∪ N) P H := by
  obtain ⟨x,px,f⟩ := lo.roofs
  obtain ⟨y,py,g⟩ := hi.roofs
  let r := min x y
  have pr : 0 < r := lt_min px py
  obtain ⟨a,b,l⟩ := f r pr (min_le_left _ _)
  obtain ⟨d,c,h⟩ := g r pr (min_le_right _ _)
  have e : Bands r a b (fun u => -c u) (fun u => -d u) := by
    refine ⟨pr,l.ca,l.cb,h.cb.neg,h.ca.neg,l.above,?_,?_,?_⟩
    · exact fun u hu => (l.top _ hu).trans (neg_nonneg.mpr (h.top _ hu))
    · exact fun u hu => neg_lt_neg (h.above _ hu)
    intro u hu
    constructor
    · intro eq
      have k : b u = 0 := le_antisymm (l.top _ hu) (eq.ge.trans' (neg_nonneg.mpr (h.top _ hu)))
      exact (l.eq _ hu).mp k
    intro m
    rw [(l.eq _ hu).mpr m,(h.eq _ hu).mpr m,neg_zero]
  obtain ⟨H,ap,t⟩ := e.cube
  have bot (u) (hu : u ∈ disk) : a u < 0 := (l.above _ hu).trans_le (l.top _ hu)
  have top (u) (hu : u ∈ disk) : 0 < -d u :=
    neg_pos.mpr ((h.above _ hu).trans_le (h.top _ hu))
  have n (p) (hp : p ∈ N) : 0 ≤ p.1 := neg_nonpos.mp (hi.nonpos _ (mem_reflected.mpr hp))
  have m (p) (hp : p ∈ N) : ‖p.2‖ < 1 :=
    (box_open.mp (hi.mid _ (mem_reflected.mpr hp))).2
  refine ⟨H,ap,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,j,k,_⟩ := (t p).2.mp hp
    exact box_closed.mpr ⟨abs_le.mpr ⟨(l.bot _ u).trans j,by linarith [h.bot _ u]⟩,u⟩
  · rintro p (hp|hp)
    · have u := disk_mem.mpr (box_open.mp (lo.mid _ hp)).2.le
      obtain ⟨j,k⟩ := l.inside _ hp
      exact (t _).2.mpr ⟨u,j,(lo.nonpos _ hp).trans (top _ u).le,Or.inl k⟩
    have u := disk_mem.mpr (m _ hp).le
    obtain ⟨j,k⟩ := h.inside _ (mem_reflected.mpr hp)
    exact (t _).2.mpr ⟨u,(bot _ u).le.trans (n _ hp),le_neg.mpr j,Or.inr (neg_le.mp k)⟩
  · rintro p (hp|hp) out
    · have u := (box_open.mp (lo.mid _ hp)).2
      obtain ⟨j,k⟩ := l.strict _ hp (fun a => out (Or.inl a))
      refine (t _).1.mpr ⟨u,j,(lo.nonpos _ hp).trans_lt (top _ (disk_mem.mpr u.le)),?_⟩
      exact k.elim (fun a => Or.inr (Or.inl a)) Or.inl
    have u := m _ hp
    obtain ⟨j,k⟩ := h.strict _ (mem_reflected.mpr hp) (fun a => out (Or.inr (mem_reflected.mp a)))
    refine (t _).1.mpr ⟨u,(bot _ (disk_mem.mpr u.le)).trans_le (n _ hp),lt_neg.mpr j,?_⟩
    exact k.elim (fun a => Or.inr (Or.inr (neg_lt.mp a))) Or.inl
  · intro p hp out
    apply lt_of_not_ge
    intro bad
    obtain ⟨u,j,k,s⟩ := (t _).2.mp bad
    rcases hp with hp|hp
    · have neg := (lo.outside _ hp).2
      have bnd := s.resolve_right (fun ge => neg.not_ge ((neg_nonneg.mpr (h.top _ u)).trans ge))
      exact (l.outside _ hp (fun a => out (Or.inl a))).elim j.not_gt bnd.not_gt
    have pos : 0 < p.1 := neg_lt_zero.mp (hi.outside _ (mem_reflected.mpr hp)).2
    have bnd := s.resolve_left (fun le => pos.not_ge (le.trans (l.top _ u)))
    have o := h.outside _ (mem_reflected.mpr hp) (fun a => out (Or.inr (mem_reflected.mp a)))
    exact o.elim (le_neg.mp k).not_gt (neg_le.mp bnd).not_gt
  · intro p hp
    apply le_of_not_gt
    intro bad
    obtain ⟨u,j,k,s⟩ := (t _).1.mp bad
    have w := disk_mem.mpr u.le
    rcases hp with hp|hp
    · have neg := (lo.outside _ hp).2
      have bnd : p.1 < b p.2 := by
        rcases s with v|v|v
        · rwa [(l.eq _ w).mpr v.le]
        · exact v
        exact False.elim (neg.not_ge ((neg_nonneg.mpr (h.top _ w)).trans v.le))
      exact (l.rim _ hp).elim j.not_ge bnd.not_ge
    have neg : -p.1 < 0 := (hi.outside _ (mem_reflected.mpr hp)).2
    have bnd : -p.1 < c p.2 := by
      rcases s with v|v|v
      · rwa [(h.eq _ w).mpr v.le]
      · exact False.elim ((neg_lt_zero.mp neg).not_ge (v.le.trans (l.top _ w)))
      exact neg_lt.mp v
    exact (h.rim _ (mem_reflected.mpr hp)).elim (lt_neg.mp k).not_ge bnd.not_ge

end
end Tame.Stack

end
