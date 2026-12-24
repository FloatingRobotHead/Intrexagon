module

public import Intrexagon.Forbidden

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {A B : Set Strip} {u : Z}

structure Detour (d : Speed A B u) where
  w : Event → Z
  cont : Continuous w
  bd : ∀ e, ‖w e‖ ≤ 1
  lip : ∀ x y : Event, 20 * dist (w x) (w y) ≤ dist x.1 y.1 + radius u y.1.2 * dist x.2 y.2
  ends : ∀ e : Event, e.2 ∉ Ioo (0:ℝ) 1 → w e = 0
  axis : ∀ e : Event, e.1.2 = u → w e = 0
  miss : ∀ e : Event, e.2 ∈ Icc (0:ℝ) 1 → e.1.2 ≠ u → d.liftAt e ∈ A →
    (e.1.1,e.1.2+w e) ∉ B

theorem Speed.detour (d : Speed A B u) (ca : IsCompact A) (cb : IsCompact B)
    (meet : MeetAt A B u) (h : NoRay A B) : Nonempty (Detour d) := by
  obtain ⟨ι,P,cover,f⟩ := d.patches ca cb meet h
  refine ⟨P.drift u,P.drift_cont u,P.drift_small u,P.drift_lip u,?_,?_,?_⟩
  · intro x e
    by_contra ne
    obtain ⟨i,k,_,_,safe⟩ := P.drift_active ne
    rw [f] at safe
    exact safe (Or.inl e)
  · intro x eq
    simp [Patches.drift,eq,radius_zero]
  intro x t n a b
  by_cases eq : P.drift u x = 0
  · rw [eq,add_zero,Prod.mk.eta] at b
    have m : x ∈ d.crashes := ⟨t,n,a,b⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover m)
    exact (smul_ne_zero (by norm_num : (1/100:ℝ) ≠ 0)
      (smul_ne_zero (radius_pos n).ne' (P.nonzero hi))) eq
  obtain ⟨i,k,pos,form,safe⟩ := P.drift_active eq
  rw [f] at safe
  rw [form] at b
  exact safe (Or.inr ⟨⟨a,b⟩,k,pos,rfl⟩)

namespace Detour
variable {d : Speed A B u} (h : Detour d)

def push (e : Event) : Strip := (e.1.1,e.1.2+h.w e)
def travel (a : Strip) (s : ℝ) := h.push (d.fall a s,s)

theorem push_cont : Continuous h.push :=
  continuous_fst.fst.prodMk (continuous_fst.snd.add h.cont)

theorem clears (a : Strip) (s : ℝ) (ha : a ∈ A) (ne : a.2 ≠ u) (s0 : s ∈ Icc (0:ℝ) 1) :
    h.travel a s ∉ B := h.miss (d.fall a s,s) s0 ne (by rwa [d.lift_fall])

theorem fixed_time (a : Strip) (s : ℝ) (e : s ∉ Ioo (0:ℝ) 1) :
    h.travel a s = d.fall a s := by
  rw [travel,push,h.ends (d.fall a s,s) e,add_zero]
theorem fixed_axis (a : Strip) (s : ℝ) (p : a.2 = u) : h.travel a s = a := by
  rw [travel,push,h.axis (d.fall a s,s) p,add_zero,Prod.mk.eta]
  simp [Speed.fall,show d.v a.2 = 0 by rw [p,d.zero]]

end Detour
end
end Tame.Flow

end
