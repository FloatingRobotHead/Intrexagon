module

public import Intrexagon.CutMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Stack
open Set Turn PL
noncomputable section

def Prepared (k : ℝ → Strip) (L t R : ℝ) :=
  ∃ F : Strip ≃ₜ Strip, Made F ∧ Thin (F ∘ k) (Icc L R) (F (k t)).2 ∧
    CanOrder (F ∘ k) L t R

variable {k : ℝ → Strip} {L t R : ℝ} {F : Strip ≃ₜ Strip}

theorem Prepared.of_preserved (a : Made F) (h : Thin k (Icc L R) (k t).2)
    (p : ∀ i ∈ Icc L R, (F (k i)).2 = (F (k t)).2 → (k i).2 = (k t).2)
    (c : CanOrder (F ∘ k) L t R) : Prepared k L t R := by
  refine ⟨F,a,?_,c⟩
  intro i hi j hj ij b d
  obtain ⟨w,m,n⟩ := h _ hi _ hj ij (p _ hi b) (p _ hj d)
  exact ⟨w,m,fun e => n (p _ ⟨hi.1.trans m.1.le,m.2.le.trans hj.2⟩ e)⟩

theorem Prepared.box {G : Space ≃ₜ Strip} {K : Knot} (h : Prepared k L t R)
    (g : Made G) (e : EqOn (trace G K) k (Icc L R)) (lt : L < t) (tr : t < R)
    (len : R < L+1) : View.BoxAt K t := by
  obtain ⟨F,a,thin,c⟩ := h
  have eq : EqOn (trace (G.trans F) K) (F ∘ k) (Icc L R) :=
    fun _ hi => congrArg F (e hi)
  have localArc : LocalArc (G.trans F) K L t R := by
    refine ⟨g.trans a,lt,tr,len,?_⟩
    intro i hi j hj ij b d
    have te := eq (show t ∈ Icc L R from ⟨lt.le,tr.le⟩)
    rw [eq hi,te] at b
    rw [eq hj,te] at d
    obtain ⟨w,m,n⟩ := thin _ hi _ hj ij b d
    refine ⟨w,m,?_⟩
    rw [eq (show w ∈ Icc L R from ⟨hi.1.trans m.1.le,m.2.le.trans hj.2⟩),te]
    exact n
  exact localArc.box (c.transfer eq.symm lt tr)

end
end Tame.Stack

namespace Tame.Level
open Set Placed Chord Stack
noncomputable section
variable {J : Camera} {K : Knot} {p L t R : ℝ}

theorem Target.prepared (s : Target J K p L t R) (v : Chosen J K p t)
    (h : Prepared (Chord.image J K p) L t R) : View.BoxAt K t := by
  obtain ⟨G,g,e⟩ := chart v.faithful (s.lt.trans s.tr).le s.live
  exact h.box g (fun _ hi => e _ hi) s.lt s.tr s.short

end
end Tame.Level

end
