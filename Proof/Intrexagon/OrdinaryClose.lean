module

public import Intrexagon.OrdinaryHalves
public import Intrexagon.TerminalSolved

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f : ℝ → Strip}
  {I P Q : Set ℝ} {F : Set Strip} {M : Strip ≃ₜ Strip} {u v : Z}

structure LocalRead (J : Camera) (K : Knot) (p : ℝ) (f : ℝ → Strip) (I : Set ℝ) : Prop where
  cont : ContinuousOn f I
  inj : InjOn f I
  thin : ∀ v, Thin f I v
  read : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f i).2 = (f j).2 → SameView J K p f I i
  ordered : ∀ i ∈ I, ∀ j ∈ I, (f j).1 < (f i).1 → (f i).2 = (f j).2 → Bond J K p j i

theorem OrdArc.local_read (h : OrdArc J K p L t R)
    (sub : Icc a c ⊆ Icc L R) (m : ∀ i, (M i).1 = i.1)
    (thin : ∀ v, Thin (M ∘ Chord.image J K p) (Icc L R) v)
    (still : ∀ i ∈ Icc a c, ∀ j ∈ Icc a c, i ≠ j →
      (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2 →
      Still (Chord.image J K p) (Icc L R) M i)
    (low : LowerBy (M ∘ Chord.image J K p) f (Icc a c)) :
    LocalRead J K p f (Icc a c) := by
  have k : Pieces (M ∘ Chord.image J K p) (Icc a c) ∅ ∅ :=
    ⟨isCompact_Icc,M.continuous.comp_continuousOn (h.track.cont.mono sub),
      M.injective.injOn.comp (h.track.inj.mono sub) (mapsTo_univ _ _),empty_subset _,empty_subset _⟩
  have r (i) (mi : i ∈ Icc a c) (j) (mj : j ∈ Icc a c) (n : i ≠ j) (e : (f i).2 = (f j).2) :
      SameView J K p f (Icc a c) i := by
    have v := still _ mi _ mj n ((low.fixed mi).symm.trans (e.trans (low.fixed mj)))
    filter_upwards [self_mem_nhdsWithin,v.filter_mono (nhdsWithin_mono _ sub)] with x y z
    exact (low.fixed y).trans (congrArg Prod.snd z)
  refine ⟨(k.lower low).cont,(k.lower low).inj,fun v =>
    thin_on (fun _ y => (low.fixed y).symm) ((thin v).mono sub),r,?_⟩
  intro i mi j mj lt e
  have n : i ≠ j := fun d => lt.ne (congrArg (fun x => (f x).1) d.symm)
  have same := (low.fixed mj).symm.trans (e.symm.trans (low.fixed mi))
  have l := (low.before mj mi same).mp lt
  simp only [Function.comp_apply,m] at l
  exact ⟨h.live _ (sub mj),h.live _ (sub mi),((r j mj i mi n.symm e.symm).here mj).symm.trans
    (e.symm.trans ((r i mi j mj n e).here mi)),l⟩

theorem OrdArc.plain (h : OrdArc J K p L t R) (sub : Icc a c ⊆ Icc L R)
    (inc : Icc a c ⊆ I) (low : LowerBy (Chord.image J K p) f I) :
    LocalRead J K p f (Icc a c) := by
  apply h.local_read (M := Homeomorph.refl _) sub (fun _ => rfl)
    (h.core.split.thin h.short h.live) (fun _ _ _ _ _ _ => Eventually.of_forall fun _ => rfl)
  obtain ⟨s,cs,m⟩ := low
  exact ⟨s,cs,fun _ v => m _ (inc v)⟩

theorem LocalRead.traced (h : LocalRead J K p f I) (k : Pieces f I P Q)
    (z : ∀ i ∈ I, ordinate J K p i ≠ 0) (w : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 →
      Bond J K p j i → ¬ OrdinaryFull J K p j i) :
    Traced J K p f I P Q := by
  intro i mi j mj l e
  have a := k.first mi
  have b := k.last mj
  have y := h.ordered i a j b l e
  have n : i ≠ j := fun d => l.ne (congrArg (fun x => (f x).1) d.symm)
  exact ⟨y,z _ a,w _ mi _ mj l y,h.read _ a _ b n e,h.read _ b _ a n.symm e.symm⟩

theorem LocalRead.cut (h : LocalRead J K p f I) (k : Pieces f I P Q)
    (off : ordinate J K p b ≠ 0) (e : (f b).2 ∈ ErrorFootprint f P Q) :
    CutFiber J K p f I P Q b := by
  refine ⟨fun m => (off m).elim,?_⟩
  rintro _ x mx eq
  refine ⟨?_,fun j mj u l => h.ordered _ mx _ mj l (eq.trans u.symm)⟩
  obtain ⟨i,⟨m,j,n,l,u⟩,d⟩ := e
  rcases eq_or_ne x i with rfl|v
  · exact h.read x mx j (k.last n) (fun e => l.ne (congrArg (fun x => (f x).1) e.symm)) u
  exact h.read x mx i (k.first m) v (eq.trans d.symm)

theorem LocalRead.opens (z : LocalRead J K p f (Icc a c))
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (ends : (a = L ∧ c = t) ∨ (a = t ∧ c = R))
    (cut : b ∈ Ioo a c) (src : CutSource J K p .plane a b c P Q)
    (diff : (f t).2 ≠ (f b).2)
    (cl : IsClosed F) (slab : SafeSlab F) (pin : f t ∈ F ∨ t ∈ Q)
    (lock : ∀ i ∈ Icc a c, f i ∈ F → i = t)
    (iso : f t ∈ F → ∀ i ∈ Icc a c, (f i).2 = (f t).2 → i = t) :
    HalfFrame f a b c t P Q F ∧ OpenMotion f a c P Q F := by
  have sub : Icc a c ⊆ Icc L R := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h.track.left
    exact h.track.right
  have d : SplitAt a b c P Q := src.order
  have k := d.pieces cut z.cont z.inj
  have mb := Ioo_subset_Icc_self cut
  have away {i} (mi : i ∈ Icc a c) (u : f i ∈ F) : (f i).2 ≠ (f b).2 := by
    rw [lock _ mi u]
    exact diff
  have fr : HalfFrame f a b c t P Q F :=
    ⟨cut,d,k,z.thin,cl,slab,fun u => away mb u rfl,lock,
      fun _ mi u e => (away (k.first mi) u e).elim,fun _ mi u e => (away (k.last mi) u e).elim⟩
  refine ⟨fr,?_⟩
  have tr := z.traced k (fun _ u => h.off _ (sub u)) (fun _ m _ n _ =>
    src.not_full h sub cut m n)
  have err := tr.errors k dust.sparse
  have good : f t ∈ F → (f t).2 ∉ ErrorFootprint f P Q := by
    rintro ft ⟨i,⟨mi,j,mj,lt,e⟩,eq⟩
    have y := iso ft i (k.first mi) eq
    have u := iso ft j (k.last mj) (e.symm.trans eq)
    exact lt.ne (congrArg (fun x => (f x).1) (u.trans y.symm))
  by_cases hit : (f b).2 ∈ ErrorFootprint f P Q
  · exact ordinary ⟨h.toTarget,h.core,dust,ends,.inl src,fr,pin,good,fun _ => diff,tr,err,
      z.cut k (h.off _ (sub mb)) hit⟩ ⟨_,hit⟩
  exact open_of_clear_cut fr err good hit

theorem LocalRead.closed (z : LocalRead J K p f (Icc a c))
    (h : OrdArc J K p L t R) (dust : Graph.CleanPlane J K p)
    (ends : (a = L ∧ c = t) ∨ (a = t ∧ c = R))
    (cut : b ∈ Ioo a c) (choice : HalfChoice J K p a b c)
    (iso : ∀ i ∈ Icc a c, (f i).2 = (f t).2 → i = t)
    (cl : IsClosed F) (slab : SafeSlab F) (pin : f t ∈ F)
    (lock : ∀ i ∈ Icc a c, f i ∈ F → i = t) :
    ClosedMotion f a b c F := by
  have bounds : b ∈ Icc L R ∧ b ≠ t := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨h.track.left (Ioo_subset_Icc_self cut),cut.2.ne⟩
    exact ⟨h.track.right (Ioo_subset_Icc_self cut),cut.1.ne'⟩
  obtain ⟨P,Q,src⟩ := choice.plan cut (h.off b bounds.1)
  obtain ⟨fr,o⟩ := z.opens h dust ends cut src
    (fun e => bounds.2 (iso _ (Ioo_subset_Icc_self cut) e.symm))
    cl slab (.inl pin) lock (fun _ => iso)
  exact fr.finish Tip.repaired o

end
end Tame.Level

end
