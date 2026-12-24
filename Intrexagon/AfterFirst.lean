module

public import Intrexagon.RightObstruction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {V : Set ℝ} {N : Strip ≃ₜ Strip}
variable {α : Bool} {duty : ℝ → Option Bool}
variable {θ : Bool}

variable {flag : Bool}

structure AfterFirst (J : Camera) (K : Knot) (p k L l t r R : ℝ) (f : ℝ → Strip)
    (α θ : Bool) (d : ℝ → Option Bool) : Prop extends Current J K p k L l r R f where
  chosen : ∀ i j, MClash f k L l r R i j → Eligible J K p l t r i →
    ∀ s, Assigned t α d i s → s = θ
  inner : ∀ i ∈ Ioo l r, ordinate J K p i = k → ∀ s, Assigned t α d i s →
    ReadsSide J K p k f (Ioo l r) i s
  atLeft : ReadsSide J K p k f (Ioo l r) l α
  atRight : ∀ s, ReadsSide J K p k f (Ioo l r) r s
  uniform : ∀ i ∈ closure (Ioo l r), ReadsSide J K p k f (Ioo l r) i (!θ)
  outer : ∀ j ∈ Icc L R, ∀ s, ReadsSide J K p k f (wings L l r R) j s

theorem highDuty_single :
    highDuty J K p l t r α duty {(!θ)} i ≠ some (!(!θ)) := by
  by_cases h : i ∈ Ioo l r ∧ ChosenHigh J K p l t r α duty {(!θ)} i i
  · obtain ⟨_,_,s,ms,u⟩ := h
    obtain rfl := mem_singleton_iff.mp ms
    exact highDuty_agrees u
  have d : highDuty J K p l t r α duty {(!θ)} i = none := ite_eq_right h
  simp [d]

theorem highDuty_tail (tr : t < r) (z : ∀ᶠ x in 𝓝 r, x < r → duty x = some θ) :
    ∀ᶠ x in 𝓝 r, x ∈ Ioo l r → highDuty J K p l t r α duty {(!θ)} x = none := by
  filter_upwards [Ioi_mem_nhds tr,z] with x h w m
  exact highDuty_none (.inr ⟨h,w m.2⟩) (by simp)

variable (q : AtRight J K p m k L a l t r R)
variable (w0 : TurnPlan J K p k L a l t r R α θ flag duty)
include q w0

theorem TurnPlan.after_first (u : Retains M k)
    (e : SelectSweep m N (M ∘ Chord.image J K p) (Icc L R) (Ioo l r)
      (wings L l r R) V k δ (highDuty J K p l t r α duty {(!θ)}))
    (g : Filtered m N (M ∘ Chord.image J K p) (Icc L R) (Ioo l r)
      (wings L l r R) V k δ (ChosenHigh J K p l t r α duty {(!θ)})) :
    AfterFirst J K p k L l t r R (N ∘ M ∘ Chord.image J K p) α θ duty := by
  refine ⟨(q.frame.current q.tgt.live u).after q.frame g,?_,?_,
    e.read (u.reads (q.tgt.live l q.frame.cuts.1)) q.ranks.tk.first (highDuty_early q.lt),
    fun _ => e.dormant (u.reads (q.tgt.live r q.frame.cuts.2)) q.ranks.tk.first
      (highDuty_tail q.tr w0.tail),?_,?_⟩
  · intro i j x z s a
    by_contra n
    have b : s = (!θ) := by revert n; cases s <;> cases θ <;> decide
    exact x.kept g ⟨z,s,mem_singleton_iff.mpr b,a⟩
  · intro i mi y s a
    exact e.read (u.reads (q.ranks.live _ (q.ranks.tk.first mi))) q.ranks.tk.first
      ((w0.labels.basic.local_sign mi y a).mono fun _ h _ => highDuty_agrees h)
  · intro i mi
    exact e.read (u.reads (q.ranks.in_first mi)) q.ranks.tk.first
      (Eventually.of_forall fun _ _ => highDuty_single)
  intro j mj s
  exact e.protected (u.reads (q.tgt.live _ mj)) q.ranks.tk.last (fun _ => highDuty_out)

theorem TurnPlan.first_step (u : Retains M k) (c : IsClosed V) (n : k ∉ V) (pos : 0 < δ) :
    ∃ N : Strip ≃ₜ Strip, AfterFirst J K p k L l t r R (N ∘ M ∘ Chord.image J K p) α θ duty ∧
      Filtered m N (M ∘ Chord.image J K p) (Icc L R) (Ioo l r)
        (wings L l r R) V k δ (ChosenHigh J K p l t r α duty {(!θ)}) := by
  have h := q.high_plan (G := {(!θ)}) w0.labels.basic
    (fun s ms => (mem_singleton_iff.mp ms).symm ▸ w0.first) u
  obtain ⟨N,e,g⟩ := h.move (q.ranks.map M) q.dist.1 c n pos
  exact ⟨N,w0.after_first q u e g,g⟩

end
end Tame.Level

end
