module

public import Intrexagon.SignedChoices

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {J : Camera} {K : Knot} {p t a b i j u q L l r R h : ℝ} {s : Bool} {m : Mode}

theorem UniformSide.restrict (h : UniformSide J K p s (Icc L R)) (la : L ≤ a) (br : b ≤ R) :
    UniformSide J K p s (Ico a b) :=
  fun _ mi => h _ ⟨la.trans mi.1,mi.2.le.trans br⟩

theorem ClearArc.one_sign (w : ClearArc J K p L t R)
    (share : ∀ i ∈ Icc L R, Shares (signal J K p) t i)
    (miss : t ∉ bothSet (signal J K p)) : ∃ s, UniformSide J K p s (Icc L R) := by
  by_cases n : Minus (signal J K p) t
  · refine ⟨false,fun _ mi a => miss ⟨w.v.zero,(share _ mi).1 ?_,n⟩⟩
    simpa [level_zero,orients] using a
  exact ⟨true,fun _ mi a => n ((share _ mi).2 (by simpa [level_zero,orients] using a))⟩

theorem ClearArc.left_flat (w : ClearArc J K p L t R)
    (v : Survey J K p t m) (lt : l < t) (rr : r < R)
    (share : ∀ i ∈ Icc L R, Shares (signal J K p) t i)
    (before : (∃ d ∈ Ico t r, StraddleB J K p m l d) ∨
      ∀ j ∈ Ico L t, Flat (signal J K p) j)
    (noF : ∀ j ∈ Icc L l, ∀ i ∈ Ioo t r, ¬ StraddleF J K p m j i)
    (side : UniformSide J K p s (Icc L R)) (mj : j ∈ Ico L l) (mi : i ∈ Ioo l r)
    (b : Bond J K p j i) (y : ordinate J K p i = 0) :
    Flat (level J K p 0) j := by
  have jt := mj.2.trans lt
  rcases lt_trichotomy i t with it|rfl|ti
  · rcases before with ⟨d,md,u⟩|z
    · have B : BPair J K p m l d := ⟨lt.trans_le md.1,u⟩
      have dr := (md.2.trans rr).le
      exact B.uniform_flat w.toTarget v mj ⟨mi.1,it.trans_le md.1⟩ dr
        (side.restrict mj.1 dr) b y
    rw [level_zero]
    exact z j ⟨mj.1,jt⟩
  · rw [level_zero]
    by_contra n
    exact w.left j ⟨mj.1,jt⟩
      ⟨⟨_,by rw [← on_alt w.v.mark]; exact b.lt,w.v.mate b.low b.same⟩,
        (share _ ⟨mj.1,(jt.trans w.tr).le⟩).full n⟩
  refine uniform_final (side.restrict mj.1 (mi.2.trans rr).le) ?_
    (noF _ (Ico_subset_Icc_self mj) _ ⟨ti,mi.2⟩) b y
  rw [level_zero]
  exact gap_at (w.v.not_flat w.fail) jt ti

theorem Twins.left_flat (w : Twins J K p m L l t r R)
    (side : UniformSide J K p s (Icc L R)) (mj : j ∈ Ico L l) (mi : i ∈ Ioo l r)
    (b : Bond J K p j i) (y : ordinate J K p i = 0) :
    Flat (level J K p 0) j := by
  exact w.st.toClearArc.left_flat w.sur w.lt w.rr w.st.share
    (w.left.guard.imp (fun z => ⟨t,⟨le_rfl,w.tr⟩,.inl z⟩) w.st.flat_left)
    (fun _ mu _ mv => w.noF _ ⟨mu.1,mu.2.trans_lt w.lt⟩ _ ⟨mv.1,(mv.2.trans w.rr).le⟩)
    side mj mi b y

theorem Twins.flat (w : Twins J K p m L l t r R)
    (side : UniformSide J K p s (Icc L R)) :
    FlatErrors J K p (Ioo l r) (wings L l r R) := by
  intro j mj i mi b y
  rcases mj with h|h
  · exact w.left_flat side h mi b y
  exact unturn_flat (w.back.left_flat side.turn ⟨sub_le_sub_left h.2 _,sub_lt_sub_left h.1 _⟩
    ⟨sub_lt_sub_left mi.2 _,sub_lt_sub_left mi.1 _⟩ b.back ((back_ordinate _ _ _ _).trans y))

end
end Tame.Level

end
