module

public import Intrexagon.OrdinaryClose

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j x y u v w r L R : ℝ} {I : Set ℝ} {A : Pt}
open Graph Level
variable {l : ℝ}
open Turn Stack Flow
variable {M N : Strip ≃ₜ Strip} {f : ℝ → Strip} {S T' : Set ℝ}

structure PreparedView (f : ℝ → Strip) (L t R : ℝ) (S : Set ℝ) (M : Strip ≃ₜ Strip) : Prop where
  approx : PL.Made M
  height : ∀ x, (M x).1 = x.1
  thin : ∀ v, Thin (M ∘ f) (Icc L R) v
  center : M (f t) = f t
  iso : ∀ i ∈ S, (M (f i)).2 = (M (f t)).2 → i = t
  fixed : ∀ i ∈ Icc L R, i ∉ S → M (f i) = f i
  same : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (M (f i)).2 = (M (f j)).2 →
    Clear.Still f (Icc L R) M i
  cross : ∀ i ∈ S, i ≠ t → ∀ j ∈ Icc L R, (f j).1 < (f i).1 →
    (M (f i)).2 = (M (f j)).2 → Clear.Still f (Icc L R) M i ∧ Clear.Still f (Icc L R) M j

theorem PreparedView.refl (q : ∀ v, Thin f (Icc L R) v)
    (iso : ∀ i ∈ S, (f i).2 = (f t).2 → i = t) :
    PreparedView f L t R S (Homeomorph.refl _) := by
  have st (i) : Clear.Still f (Icc L R) (Homeomorph.refl _) i := Eventually.of_forall fun _ => rfl
  exact ⟨(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,fun _ => rfl,q,rfl,
    iso,fun _ _ _ => rfl,fun i _ _ _ _ _ => st i,fun i _ _ j _ _ _ => ⟨st i,st j⟩⟩

theorem PreparedView.isolated (w : PreparedView f L t R S M)
    {g : ℝ → Strip} (a : I ⊆ S) (mt : t ∈ I) (b : LowerBy (M ∘ f) g I) :
    ∀ i ∈ I, (g i).2 = (g t).2 → i = t :=
  fun _ mi e => w.iso _ (a mi) ((b.fixed mi).symm.trans (e.trans (b.fixed mt)))

theorem PreparedView.left (w : PreparedView (Chord.image J K p) L t R S M)
    (h : OrdArc J K p L t R) (dust : CleanPlane J K p)
    (q : QuietAxis J K p L t t) (l : Icc L t ⊆ S)
    (op : OpenHalves f L t R) (low : LowerBy (M ∘ Chord.image J K p) f (Icc L t)) :
    LeftCut f L t := by
  have r := h.local_read h.track.left w.height w.thin
    (fun _ m _ n => w.same _ (l m) _ (l n)) low
  have iso := w.isolated l (right_mem_Icc.mpr h.lt.le) low
  intro δ pos
  obtain ⟨b,mb,_,c⟩ := h.left q (sub_lt_self _ pos)
  have cut : b ∈ Ioo L t := ⟨(max_lt_iff.mp mb.1).1,mb.2⟩
  have lock : ∀ i ∈ Icc L t, f i ∈ abovePlane → i = t :=
    fun i mi u => mi.2.eq_or_lt.resolve_right (fun it => (op.below i ⟨mi.1,it⟩).not_ge u)
  exact ⟨b,mb,(r.closed h dust (.inl ⟨rfl,rfl⟩) cut c iso above_closed above_safe
    op.zero.ge lock).left δ pos⟩

theorem PreparedView.right (w : PreparedView (Chord.image J K p) L t R S M)
    (h : OrdArc J K p L t R) (dust : CleanPlane J K p)
    (q : QuietAxis J K p L t R) (l : Icc t R ⊆ S)
    (op : OpenHalves f L t R) (low : LowerBy (M ∘ Chord.image J K p) f (Icc t R)) :
    RightCut f t R := by
  have r := h.local_read h.track.right w.height w.thin
    (fun _ m _ n => w.same _ (l m) _ (l n)) low
  have iso := w.isolated l (left_mem_Icc.mpr h.tr.le) low
  intro δ pos
  obtain ⟨b,mb,_,c⟩ := h.right q (lt_add_of_pos_right _ pos)
  have cut : b ∈ Ioo t R := ⟨mb.1,(lt_min_iff.mp mb.2).1⟩
  have lock : ∀ i ∈ Icc t R, f i ∈ belowPlane → i = t :=
    fun i mi u => (mi.1.eq_or_lt.resolve_right (fun ti => (op.above i ⟨ti,mi.2⟩).not_ge u)).symm
  exact ⟨b,mb,(r.closed h dust (.inr ⟨rfl,rfl⟩) cut c iso below_closed below_safe
    op.zero.le lock).right δ pos⟩

end
end Tame.Angle

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t b c i k L l r R : ℝ} {g : ℝ → Strip} {δ : ℝ}
  {M : Strip ≃ₜ Strip} {u : Z}

theorem OrdArc.box_of_cuts {N : Strip ≃ₜ Strip} (h : OrdArc J K p L t R)
    (thin : ∀ v, Thin g (Icc L R) v) (n : PL.Made N)
    (a : LowerBy g (N ∘ Chord.image J K p) (Icc L t))
    (b : LowerBy g (N ∘ Chord.image J K p) (Icc t R))
    (op : OpenHalves (N ∘ Chord.image J K p) L t R)
    (l : LeftCut (N ∘ Chord.image J K p) L t)
    (r : RightCut (N ∘ Chord.image J K p) t R) : View.BoxAt K t := by
  have thin (v) : Thin (N ∘ Chord.image J K p) (Icc L R) v := by
    apply thin_on _ (thin v)
    intro i mi
    rcases le_total i t with u|u
    · exact (a.fixed ⟨mi.1,u⟩).symm
    exact (b.fixed ⟨u,mi.2⟩).symm
  have y : Prepared (Chord.image J K p) L t R := ⟨N,n,thin _,op.independent l r⟩
  obtain ⟨G,g,e⟩ := chart h.core.faithful (h.lt.trans h.tr).le h.live
  exact y.box g (fun _ hi => e _ hi) h.lt h.tr h.short

theorem OrdArc.separate (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (iso : IsolatedAxis J K p L t R) (miss : Missing (StraddleB J K p .plane) L t R) :
    View.BoxAt K t := by
  have o := iso.order h.toTarget
  obtain ⟨M,ap,op,left,right⟩ := h.track.split o (h.misses dust.sparse miss o)
  have thin := h.core.split.thin h.short h.live
  have w := Angle.PreparedView.refl (t := t) thin iso
  exact h.box_of_cuts thin ap left right op
    (w.left h dust (iso.quiet.half h.tr.le) h.track.left op left)
    (w.right h dust iso.quiet h.track.right op right)

end
end Tame.Level

end
