module

public import Intrexagon.Reverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Filter Topology Set
noncomputable section

def Permitted (g : ℝ → ℝ) (i j k l x : ℝ) :=
  (j < x ∧ x < k ∧ Available₁ g i j k l) ∨
  (i < x ∧ x < j ∧ Available₂ g i j k l) ∨
  (k < x ∧ x < l ∧ Available₂ g l k j i)

def Success (g : ℝ → ℝ) (i j k l : ℝ) := ∃ x, 0 < g x ∧ Permitted g i j k l x

def Rules (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ i j k l, Linked J K i j k l p →
    Success (signal J K p) i j k l ∨ Success (-(signal J K p)) i j k l → Minor.HasCertificate K

def opposite (J : Camera) : Camera := ⟨J.L,J.X,-J.Y⟩

variable {J : Camera} {K : Knot} {p x i j k l : ℝ}

theorem opposite_signal (J : Camera) (K : Knot) (p : ℝ) :
    signal (opposite J) K p = -(signal J K p) := by
  funext u
  simp [signal,opposite]

theorem Faithful.opposite (f : Faithful J) : Faithful (Support.opposite J) :=
  fun u a b c => f u a b (by simpa [Support.opposite] using c)

theorem Linked.opposite (z : Linked J K i j k l p) : Linked (Support.opposite J) K i j k l p := by
  have rel {u a b} (h : AtPlane J K p u a b) : AtPlane (Support.opposite J) K p u a b :=
    ⟨h.height,h.denom,h.horiz,by rw [opposite_signal,Pi.neg_apply,h.level,neg_zero]⟩
  obtain ⟨o,x,y,a,b,c,d,h₁,h₂,h₃,h₄,ac,db⟩ := z
  exact ⟨o,x,y,a,b,c,d,rel h₁,rel h₂,rel h₃,rel h₄,ac,db⟩

theorem success_test (h : Tests J K p) (r : Tests J K.back (-p))
    (z : Linked J K i j k l p) (s : Success (signal J K p) i j k l) :
    Minor.HasCertificate K := by
  obtain ⟨x,pos,ok⟩ := s
  rcases ok with a | b | ⟨kx,xl,av⟩
  · exact h i j k l x z pos (Or.inl a)
  · exact h i j k l x z pos (Or.inr b)
  · apply Minor.HasCertificate.back
    apply r _ _ _ _ (backwards x) z.back (by rwa [back_signal])
    refine Or.inr ⟨back_order xl,back_order kx,?_⟩
    exact av.imp (fun q => ⟨back_plus q.1,q.2.imp back_plus back_minus⟩)
      (fun q => ⟨back_minus q.1,q.2.imp back_minus back_plus⟩)

end
end Tame.Support

end
