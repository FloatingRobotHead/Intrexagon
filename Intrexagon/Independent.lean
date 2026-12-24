module

public import Intrexagon.OrderedSeparation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Turn Stack PL
noncomputable section

def LeftCut (k : ℝ → Strip) (L t : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ l ∈ Ioo (max L (t-δ)) t, ∃ M : Strip ≃ₜ Strip,
    Made M ∧ Small M δ ∧ (∀ x : Strip, 0 ≤ x.1 → M x = x) ∧
      EitherOrder (M ∘ k) (Icc L l) (Icc l t)

def RightCut (k : ℝ → Strip) (t R : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ r ∈ Ioo t (min R (t+δ)), ∃ M : Strip ≃ₜ Strip,
    Made M ∧ Small M δ ∧ (∀ x : Strip, x.1 ≤ 0 → M x = x) ∧
      EitherOrder (M ∘ k) (Icc t r) (Icc r R)

variable {L t R : ℝ} {k : ℝ → Strip}

theorem OpenHalves.independent (s : OpenHalves k L t R) (a : LeftCut k L t)
    (b : RightCut k t R) : CanOrder k L t R := by
  intro δ pos
  obtain ⟨l,⟨ll,lt⟩,F,ap,sm,left,o⟩ := a δ pos
  obtain ⟨r,⟨tr,rr⟩,G,bp,sn,right,p⟩ := b δ pos
  obtain ⟨Ll,dl⟩ := max_lt_iff.mp ll
  obtain ⟨rR,rd⟩ := lt_min_iff.mp rr
  have f (x : Strip) (h : x.1 ≤ 0) : (F x).1 ≤ 0 := by
    by_contra! bad
    exact bad.not_ge ((F.injective (left _ bad.le)).symm ▸ h)
  have g (x : Strip) (h : 0 ≤ x.1) : 0 ≤ (G x).1 := by
    by_contra! bad
    exact bad.not_ge ((G.injective (right _ bad.le)).symm ▸ h)
  have lo (i) (m : i ∈ Icc L t) : (k i).1 ≤ 0 := by
    rcases m.2.eq_or_lt with rfl|h
    · exact s.zero.le
    exact (s.below i ⟨m.1,h⟩).le
  have hi (j) (m : j ∈ Icc t R) : 0 ≤ (k j).1 := by
    rcases m.1.eq_or_lt with rfl|h
    · exact s.zero.ge
    exact (s.above j ⟨h,m.2⟩).le
  have fe : EqOn (F ∘ k) (F.trans G ∘ k) (Icc L t) := fun _ m =>
    (right _ (f _ (lo _ m))).symm
  have ge : EqOn (G ∘ k) (F.trans G ∘ k) (Icc t R) := fun _ m =>
    congrArg G (left _ (hi _ m)).symm
  refine ⟨l,⟨dl,lt⟩,r,⟨tr,rd⟩,F.trans G,ap.trans bp,?_,Or.inr ⟨?_,?_,?_⟩⟩
  · intro x
    rw [Homeomorph.trans_apply]
    rcases le_total x.1 0 with h|h
    · rw [right _ (f _ h)]
      exact sm x
    rw [left _ h]
    exact sn x
  · intro i mi j mj _
    rw [← fe mi,← ge mj]
    exact (f _ (lo _ mi)).trans (g _ (hi _ mj))
  · exact o.transfer fe (Icc_subset_Icc_right lt.le) (Icc_subset_Icc_left Ll.le)
  exact p.transfer ge (Icc_subset_Icc_right rR.le) (Icc_subset_Icc_left tr.le)

end
end Tame.Flow

namespace Tame.Level
open Set Turn Stack PL Flow Chord Placed Support
noncomputable section

variable {J : Camera} {K : Knot} {p L t R : ℝ} {m : Mode}

def Independent (J : Camera) (K : Knot) (p L t R : ℝ) :=
  ∀ ε f, Parted J K p L t R ε f → LeftCut f L t ∧ RightCut f t R

theorem OrderedSides.prepare_halves (h : OrderedSides J K p m L t R)
    (v : Chosen J K p t) (fail : ¬ View.BoxAt K t)
    (sp : Split J K p) (dust : Dust J K p m)
    (cut : Independent J K p L t R) : Prepared (Chord.image J K p) L t R := by
  obtain ⟨ε,M,a,part⟩ := h.part v fail sp dust
  obtain ⟨l,r⟩ := cut _ _ part
  exact Prepared.of_preserved a (sp.thin h.short h.live _) (fun _ mi => part.refines h mi)
    (part.split.independent l r)

end
end Tame.Level

end
