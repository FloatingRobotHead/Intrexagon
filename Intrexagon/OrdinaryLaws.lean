module

public import Intrexagon.GuardConsequences

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c i j : ℝ} {V U : Pt}

structure OrdinaryLaws (J : Camera) (K : Knot) (p : ℝ) : Prop where
  faithful : Faithful J
  split : Split J K p
  traces : ∀ {a c : ℝ} {V : Pt}, Bond J K p a c → V ≠ 0 →
    TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) a →
    TraceOf (fun i => det V (proj J K p i - proj J K p c) = 0) c →
    V.2 = 0 ∧ ordinate J K p c = 0

theorem LineLaw.ordinary (h : LineLaw J K p .plane) : OrdinaryLaws J K p := by
  refine ⟨h.faithful,h.split,?_⟩
  intro a c V f nz ha hc
  obtain ⟨d,s,_⟩ := h.traced f nz (by rw [sub_self]; simp [det]) ha hc
  exact ⟨d,s.resolve_right (by rintro ⟨⟩)⟩

theorem OrdinaryLaws.lines (h : OrdinaryLaws J K p) : LineLaw J K p .plane := by
  refine ⟨h.faithful,h.split,?_⟩
  intro a c V U f nz on ha hc
  obtain ⟨d,z⟩ := h.traces f nz (ha.mono fun _ r => (det_shift on _).trans r)
    (hc.mono fun _ r => (det_shift on _).trans r)
  exact ⟨d,Or.inl z,Or.inl z⟩

theorem LineLaw.back (h : LineLaw J K p .plane) : LineLaw J K.back (-p) .plane := by
  refine ⟨h.faithful,split_back h.split,?_⟩
  intro a c V U f nz on ha hc
  have v : Bond J K p (backwards a) (backwards c) := by
    simpa only [back_twice,neg_neg] using f.back
  have tr (u) (y : TraceOf (fun i => det V (proj J K.back (-p) i - U) = 0) u) :
      TraceOf (fun i => det V (proj J K p i - U) = 0) (backwards u) := by
    apply (back_cont.tendsto u).frequently
    apply Frequently.mono y
    intro x hx
    filter_upwards [(back_tendsto x).eventually hx] with i k
    simpa only [reverse_proj,back_back] using k
  rw [reverse_proj] at on
  obtain ⟨d,s,_⟩ := h.traced v nz on (tr _ ha) (tr _ hc)
  have z : ordinate J K.back (-p) c = 0 := by
    rw [ordinate,reverse_proj]
    exact s.resolve_right (by rintro ⟨⟩)
  exact ⟨d,Or.inl z,Or.inl z⟩

end
end Tame.Level

end
