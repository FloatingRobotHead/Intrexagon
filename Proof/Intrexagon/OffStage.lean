module

public import Intrexagon.Aligned

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def trimmed (J : Camera) (K : Knot) (p : ℝ) (P : Set ℝ) :=
  {i ∈ P | ordinate J K p i ≠ 0}

structure OffStage (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (s : Bool)
    (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q : Set ℝ)
    (F : Set Strip) (δ : ℝ) : Prop where
  appr : PL.Made M
  short : Stack.Small M δ
  fixed : EqOn M id F
  stop : EqOn M id (otherSide s)
  line : m = .straight → WholeBefore (M ∘ f) (trimmed J K p P) (trimmed J K p Q)
  plane : m = .plane → (M : Strip → Strip) = id
  horiz : ∀ i ∈ I, (M (f i)).2.1 = (f i).2.1
  thin : ∀ L R, Icc L R ⊆ I → (∀ u, Thin f (Icc L R) u) →
    ∀ u, Thin (M ∘ f) (Icc L R) u

variable {p i j b L R δ : ℝ} {J : Camera} {K : Knot} {m : Mode} {I P Q : Set ℝ} {s : Bool}
  {f g : ℝ → Strip} {M : Strip ≃ₜ Strip} {F : Set Strip}

theorem Aligned.fixed_iff (a : Aligned J K p s I f)
    (u : EqOn M id (otherSide s)) (mi : i ∈ I) :
    M (f i) ∈ otherSide s ↔ ordinate J K p i = 0 := by
  rw [← a.side i mi]
  constructor
  · intro z
    have e : M (M (f i)) = M (f i) := u z
    exact (M.injective e) ▸ z
  intro z
  have e : M (f i) = f i := u z
  rwa [e]

theorem Aligned.match_zero (a : Aligned J K p s I f)
    (u : EqOn M id (otherSide s)) (mi : i ∈ I) (mj : j ∈ I)
    (e : (M (f i)).2 = (M (f j)).2) :
    ordinate J K p i = 0 ↔ ordinate J K p j = 0 := by
  rw [← a.fixed_iff u mi,← a.fixed_iff u mj]
  change weight s * (M (f i)).2.2 ≤ 0 ↔ weight s * (M (f j)).2.2 ≤ 0
  rw [e]

theorem Aligned.thin_after (a : Aligned J K p s I f)
    (u : LowerBy (Chord.image J K p) g I)
    (same : ∀ i ∈ I, ordinate J K p i ≠ 0 → f i = g i)
    (stop : EqOn M id (otherSide s))
    (pres : ∀ L R, Icc L R ⊆ I → (∀ z, Thin g (Icc L R) z) →
      ∀ z, Thin (M ∘ g) (Icc L R) z)
    (pre : ∀ L R, Icc L R ⊆ I → ∀ z, Thin (Chord.image J K p) (Icc L R) z)
    (inc : Icc L R ⊆ I) (tf : ∀ z, Thin f (Icc L R) z) :
    ∀ z, Thin (M ∘ f) (Icc L R) z := by
  intro z i mi j mj lt xi xj
  have gi : i ∈ I := inc mi
  have gj : j ∈ I := inc mj
  have iff := a.match_zero stop gi gj (xi.trans xj.symm)
  by_cases zero : ordinate J K p i = 0
  · have yi : M (f i) = f i := stop ((a.side i gi).mpr zero)
    have yj : M (f j) = f j := stop ((a.side j gj).mpr (iff.mp zero))
    obtain ⟨w,mw,n⟩ := tf z _ mi _ mj lt ((congrArg Prod.snd yi).symm.trans xi)
      ((congrArg Prod.snd yj).symm.trans xj)
    refine ⟨w,mw,fun y => ?_⟩
    have gw := inc (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self mw))
    have yw := (a.match_zero stop gi gw (xi.trans y.symm)).mp zero
    have z0 : M (f w) = f w := stop ((a.side _ gw).mpr yw)
    exact n ((congrArg Prod.snd z0).symm.trans y)
  have t0 := pres _ _ inc (fun z => thin_on (fun _ e => (u.fixed (inc e)).symm)
    (pre _ _ inc z))
  have ix : ((M ∘ g) i).2 = z := by rwa [Function.comp_apply,← same i gi zero]
  have jx : ((M ∘ g) j).2 = z := by
    rw [Function.comp_apply,← same j gj (mt iff.mpr zero)]
    exact xj
  obtain ⟨w,mw,n⟩ := t0 z _ mi _ mj lt ix jx
  refine ⟨w,mw,fun y => ?_⟩
  have gw := inc (Icc_subset_Icc mi.1 mj.2 (Ioo_subset_Icc_self mw))
  have yw := mt (a.match_zero stop gi gw (xi.trans y.symm)).mpr zero
  apply n
  rw [Function.comp_apply,← same w gw yw]
  exact y

def OffOrders (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (I P Q : Set ℝ) :=
  m = .straight → ∀ (g : ℝ → Strip), LowerBy (Chord.image J K p) g I →
    ∀ F, IsClosed F → (∀ x : Strip, x.2.2 = 0 → x ∈ F) →
    FreeSigned J K p .straight g (trimmed J K p P) (trimmed J K p Q) F →
      ClearsSigned J K p .straight g I (trimmed J K p P) (trimmed J K p Q) F

def LowRoom (J : Camera) (K : Knot) (p : ℝ)
    (f : ℝ → Strip) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → f j ∉ F ∧ (ordinate J K p i ≠ 0 → f i ∉ F)

theorem Aligned.preliminary (a : Aligned J K p s I f)
    (p0 : P ⊆ I) (q0 : Q ⊆ I)
    (pre : ∀ L R, Icc L R ⊆ I → ∀ z, Thin (Chord.image J K p) (Icc L R) z)
    (off : OffOrders J K p m I P Q) (cf : IsClosed F) (pos : 0 < δ)
    (out : LowRoom J K p f P Q F) :
    ∃ M, OffStage J K p m s M f I P Q F δ := by
  cases m with
  | plane =>
    exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun x => by simpa using pos,fun _ _ => rfl,fun _ _ => rfl,(by intro z; cases z),
      fun _ => rfl,fun _ _ => rfl,fun _ _ _ h => h⟩
  | straight =>
    obtain ⟨g,u,same⟩ := a.raw
    have out' : FreeSigned J K p .straight g (trimmed J K p P) (trimmed J K p Q)
        (F ∪ otherSide s) := by
      rintro i ⟨mi,yi⟩ j ⟨mj,yj⟩ b _
      rw [← same _ (p0 mi) yi,← same _ (q0 mj) yj]
      obtain ⟨y,x⟩ := out _ mi _ mj b
      exact ⟨not_or.mpr ⟨x yi,mt (a.side _ (p0 mi)).mp yi⟩,
        not_or.mpr ⟨y,mt (a.side _ (q0 mj)).mp yj⟩⟩
    have zero : ∀ x : Strip, x.2.2 = 0 → x ∈ F ∪ otherSide s :=
      fun _ z => Or.inr (by simp [otherSide,z])
    obtain ⟨M,h,_⟩ := off rfl _ u _ (cf.union (other_closed s)) zero out' δ pos
    have stop := h.fixed.mono subset_union_right
    refine ⟨M,h.appr,h.short,h.fixed.mono subset_union_left,stop,?_,(by intro z; cases z),
      ?_,fun _ _ => a.thin_after u same stop h.thin pre⟩
    · rintro _ i ⟨mi,yi⟩ j ⟨mj,yj⟩
      simp only [Function.comp_apply,same _ (p0 mi) yi,same _ (q0 mj) yj]
      exact h.order (fun _ _ => Or.inr rfl) i ⟨mi,yi⟩ j ⟨mj,yj⟩
    intro i mi
    by_cases z : ordinate J K p i = 0
    · have e : M (f i) = f i := stop ((a.side _ mi).mpr z)
      rw [e]
    rw [same _ mi z]
    exact h.horiz _ mi

end
end Tame.Level

end
