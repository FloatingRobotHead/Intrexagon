module

public import Intrexagon.LocalRepairs
public import Intrexagon.BelowEject
public import Intrexagon.FreeVisits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q B : Set ℝ} {F : Set Strip} {δ : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

theorem AtFiber.ejected (h : AtFiber J K p f I u) {S : ℝ → ℝ → Prop}
    (e : Eject f I S F u B M) : AtFiber J K p (M ∘ f) I u := by
  intro i m
  filter_upwards [(e.removes i m.1 m.2).2,h i (e.visits m)] with j a b using a.trans b

theorem AtFiber.view (o : AtFiber J K p f I u) (m : i ∈ visits f I u) :
    SameView J K p f I i :=
  (o _ m).mono fun _ e => congrArg Prod.snd e

theorem MiddleData.weak_contact (h : MiddleData J K p L l t r R f)
    (o : AtFiber J K p f (Icc L R) u) (nz : u.2 ≠ 0)
    (m : i ∈ visits f (Icc L R) u) (n : j ∈ visits f (Icc L R) u)
    (a : (f j).1 < (f i).1) (b : ¬ Force J K p j i) :
    OrdinaryContact J K p f (Icc L R) i j := by
  have y := (o.view m).here m.1
  have x := (o.view n).here n.1
  have g : Bond J K p j i := by
    refine ⟨h.target.live _ n.1,h.target.live _ m.1,
      x.symm.trans (n.2.trans (m.2.symm.trans y)),?_⟩
    rw [o.here m,o.here n] at a
    exact a
  exact ⟨g,(congrArg Prod.snd (y.symm.trans m.2)).trans_ne nz,fun r => b ⟨g,r⟩,
    o.view m,o.view n⟩

theorem MiddleData.removable (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (o : AtFiber J K p f (Icc L R) (f b).2)
    (nz : (f b).2.2 ≠ 0) (q : ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 →
      i ≠ b ∧ ¬ Force J K p b i ∧ ¬ Force J K p i b) :
    RemovableAt f (Icc L R) b B := by
  intro i mi n
  obtain ⟨d,u,v⟩ := q _ mi n
  have w : b ∈ visits f (Icc L R) (f b).2 := ⟨s.mem,rfl⟩
  rcases lt_trichotomy (f i).1 (f b).1 with l|l|l
  · exact can_weak_below h.frame.whole h.frame.cont s.mem n.1 d n.2 h.dust.sparse
      (h.weak_contact o nz w n l v)
  · exact (d (h.frame.inj n.1 s.mem (Prod.ext l n.2))).elim
  exact can_weak h.frame.whole h.frame.cont s.mem n.1 d n.2 h.dust.sparse
    (h.weak_contact o nz n w l u)

theorem wall_free (u : Z) (pos : 0 < δ) : ColumnFree (wall u δ) u :=
  fun x e m => m (show x.2 ∈ ball u δ by rw [e]; exact mem_ball_self pos)

theorem RigidPairs.framed (rigid : RigidPairs f I (adverse f P Q) M)
    (height : ∀ x, (M x).1 = x.1) (k : Pieces f I P Q) (w : WeakErrors f I P Q) :
    FramedErrors (M ∘ f) I P Q := by
  apply parallel_errors (G := Homeomorph.refl _) k w (fun _ _ => rfl)
  intro i mi j mj l a
  simp only [Function.comp_apply,height] at l a
  obtain ⟨r,s⟩ := rigid j (k.last mj) i (k.first mi) ⟨mj,mi,l⟩ a.symm
  rw [s.at_point (k.first mi),r.at_point (k.last mj)] at a
  exact ⟨l,a,.inl ⟨s,r⟩⟩

theorem Exhausted.repair (e : Exhausted f I P Q b (wall (f b).2 δ) B M)
    (k : Pieces f I P Q) (w : WeakErrors f I P Q)
    (cover : ∀ i ∈ P, ∀ j ∈ Q, (f j).1 < (f i).1 → (f j).2 = (f b).2 → i ∈ B) :
    Repair f I P Q b δ M ∧ RigidPairs f I (adverse f P Q) M := by
  have off (i j) (s : adverse f P Q i j) (a : (M (f i)).2 = (M (f j)).2) :
      (M (f i)).2 ≠ (f b).2 := fun p =>
    (e.fiber j (k.first s.2.1) (a.symm.trans p)).2
      (cover _ s.2.1 _ s.1 s.2.2 (e.fiber _ (k.last s.1) p).1)
  have rigid : RigidPairs f I (adverse f P Q) M :=
    fun i mi j mj t a => e.kept i mi j mj t a (off i j t a)
  refine ⟨⟨e.approx,e.height,e.fixed,e.thin,rigid.framed e.height k w,?_⟩,rigid⟩
  rintro ⟨i,⟨mi,j,mj,l,a⟩,y⟩
  simp only [Function.comp_apply,e.height,e.center] at l y
  exact off j i ⟨mj,mi,l⟩ a.symm (a.symm.trans y)

theorem PreparedPair.right_weak (h : PreparedPair J K p L l t r R f)
    (d : proj J K p l ≠ proj J K p r) (nz : ordinate J K p r ≠ 0)
    (weak : MiddleWeak J K p l r) : Repairable f L l r R r := by
  intro δ pos
  have a := h.cuts l (.inl rfl)
  have c := h.cuts r (.inr rfl)
  have y : (f l).2 ≠ (f r).2 := by rw [a,c]; exact d
  have b := h.frame.single y (b := r) (.inr rfl)
  have z : (f r).2.2 ≠ 0 := by rw [c]; exact nz
  have o : AtFiber J K p f (Icc L R) (f r).2 := by
    rw [c]
    exact (h.read r (.inr rfl) nz).fiber
  have s : RemovableAt f (Icc L R) r (Ioo l r) :=
    h.removable b o z (fun i mi _ => ⟨mi.2.ne,weak i mi⟩)
  obtain ⟨M,e,_⟩ := h.exhaust_cover b (wall_closed _ _) (wall_free _ pos).free
    (h.removable_cover b s)
  exact ⟨M,(e.repair h.frame.pieces h.weak (fun _ a _ _ _ _ => a)).1⟩

end
end Tame.Level

end
