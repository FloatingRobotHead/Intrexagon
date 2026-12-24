module

public import Intrexagon.GuardConsequences

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support
noncomputable section

def OnlyWeak (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (x h : ℝ) :=
  ¬ Distinguished J K p m (ordinate J K p h) → Bond J K p x h → ¬ OrdinaryFull J K p x h

def WeakMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R : ℝ) :=
  ∀ h ∈ Ioo l r, (∀ x ∈ Ico L l, OnlyWeak J K p m x h) ∧
    (∀ y ∈ Ioc r R, OnlyWeak J K p m y h)

def MissingMiddle (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (L l r R : ℝ) :=
  ∀ h ∈ Ioo l r, (∀ x ∈ Ico L l, Deficient J K p m x h) ∧
    (∀ y ∈ Ioc r R, Deficient J K p m y h)

variable {a b d p t i x h L l r R : ℝ} {J : Camera} {K : Knot} {m : Mode}

theorem Deficient.only (z : Deficient J K p m x h) : OnlyWeak J K p m x h :=
  fun _ => z.weak

theorem MissingMiddle.weak (z : MissingMiddle J K p m L l r R) : WeakMiddle J K p m L l r R :=
  fun _ e => ⟨fun _ g => ((z _ e).1 _ g).only,fun _ g => ((z _ e).2 _ g).only⟩

theorem CompletePair.hard (f : CompletePair J K p m i t)
    (b : Bond J K p i t) (v : Chosen J K p t) : Hard J K p t i := by
  have m := v.mate b.low b.same
  have z : ordinate J K p t = 0 := by rw [ordinate,on_proj v.mark]
  have w := f.signs b z
  rw [level_zero] at w
  exact ⟨⟨_,by rw [← on_alt v.mark]; exact b.lt,m⟩,w⟩

theorem Guards.right_rule (g : Guards J K p m L a l t d r R)
    (s : Target J K p L t R) (v : Survey J K p t m) (mh : h ∈ Ioo l r)
    (mx : x ∈ Ioc r R) : Deficient J K p m x h :=
  s.guarded_rev v g.start (g.al.trans_lt mh.1) mh.2 mx.1 mx.2 g.f

theorem Guards.early (g : Guards J K p m L a l t d r R)
    (s : Target J K p L t R) (v : Survey J K p t m)
    (lh : l < h) (hd : h < d) (mx : x ∈ Ico L l) : Deficient J K p m x h :=
  s.guarded v mx.1 mx.2 lh hd g.dr g.b

theorem Covered.missing (g : Covered J K p m L l t r R)
    (s : Target J K p L t R) (v : Survey J K p t m) : MissingMiddle J K p m L l r R := by
  obtain ⟨a,d,g,rd⟩ := g
  intro h mh
  exact ⟨fun _ z => g.early s v mh.1 (mh.2.trans_le rd) z,fun _ z => g.right_rule s v mh z⟩

theorem Target.only_left (s : Target J K p L t R) (lx : L ≤ x) (xh : x < h)
    (hr : h ≤ R) (n : ¬ StraddleF J K p m x h) : OnlyWeak J K p m x h := by
  intro o b f
  have y : CompletePair J K p m x h := Or.inl f
  exact n (y.forward b (fun e => o ⟨(e.distinguished xh).1,Or.inr (e.distinguished xh).2⟩)
    (s.walk lx hr))

theorem Target.only_right (s : Target J K p L t R) (lh : L ≤ h) (hx : h < x)
    (xr : x ≤ R) (n : ¬ StraddleB J K p m h x) : OnlyWeak J K p m x h := by
  intro o b f
  have y : CompletePair J K p m x h := Or.inl f
  have e : ¬ Earlier J K p m x h := by
    intro u
    have d := u.distinguished hx
    rw [b.on] at d
    exact o ⟨d.1,Or.inr d.2⟩
  exact n (y.straddle b e (s.walk lh xr))

theorem chosen_zero (v : Chosen J K p t) : ordinate J K p t = 0 := by
  rw [ordinate,on_proj v.mark]

end
end Tame.Level

end
