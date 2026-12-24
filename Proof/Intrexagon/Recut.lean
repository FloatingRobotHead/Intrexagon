module

public import Intrexagon.AfterLow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {δ ε : ℝ} {M : Strip ≃ₜ Strip} {u v : Z}

structure Recut (J : Camera) (K : Knot) (p L l t c r R : ℝ) : Prop where
  inside : c ∈ Ioc t r
  clear : ∀ j ∈ Icc c r, ordinate J K p j ≠ 0 ∧ proj J K p j ≠ proj J K p l
  free : ∀ i ∈ Ioo l c, ∀ j ∈ Ioc c r, Bond J K p j i → ¬ OrdinaryFull J K p j i

theorem Recut.weak (v : Recut J K p L l t c r R)
    (h : WeakMiddle J K p .plane L l r R) : WeakMiddle J K p .plane L l c R := by
  intro i mi
  have a := h _ (Ioo_subset_Ioo le_rfl v.inside.2 mi)
  refine ⟨a.1,?_⟩
  intro j mj
  rcases le_or_gt j r with y|y
  · exact fun _ => v.free i mi j ⟨mj.1,y⟩
  exact a.2 j ⟨y,mj.2⟩

theorem Recut.frame (v : Recut J K p L l t c r R)
    (h : PairFrame f L l r R) (lt : l < t) : PairFrame f L l c R :=
  ⟨h.left,lt.trans v.inside.1,v.inside.2.trans_lt h.right,h.cont,h.inj,h.thin⟩

theorem Recut.margin (v : Recut J K p L l t c r R)
    (h : Target J K p L t R) (rr : r ≤ R) :
    ∃ ε > 0, ∀ j ∈ Icc c r, ε + ε < |ordinate J K p j| := by
  have u : Icc c r ⊆ Icc L R := Icc_subset_Icc (h.lt.trans v.inside.1).le rr
  obtain ⟨j,mj,b⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr v.inside.2)
    (h.cont_proj.snd.abs.mono u)
  have a := abs_pos.mpr (v.clear _ mj).1
  exact ⟨|ordinate J K p j|/3,by positivity,fun i mi =>
    lt_of_lt_of_le (by linarith only [a]) (show |ordinate J K p j| ≤ |ordinate J K p i| from b mi)⟩

theorem Recut.next (_v : Recut J K p L l t c r R) (mj : j ∈ wings L l c R) :
    j ∈ wings L l r R ∨ j ∈ Icc c r := by
  rcases mj with a|a
  · exact .inl (.inl a)
  rcases le_or_gt j r with e|e
  · exact .inr ⟨a.1.le,e⟩
  exact .inl (.inr ⟨e,a.2⟩)

theorem Recut.fixed (v : Recut J K p L l t c r R)
    (w : ∀ j ∈ Icc c r, ε + ε < |ordinate J K p j|)
    (h : PairFrame (Chord.image J K p) L l r R) (lt : l < t)
    (s : Stack.Small M ε) (a : StillAway J K p .plane (Chord.image J K p) (Icc L R) ε M)
    (mj : j ∈ Icc c r) (mi : i ∈ Icc L R)
    (e : (M (Chord.image J K p i)).2 = (M (Chord.image J K p j)).2) :
    M (Chord.image J K p i) = Chord.image J K p i ∧
      M (Chord.image J K p j) = Chord.image J K p j ∧
      ¬ Signed .plane (ordinate J K p i) := by
  have o := ordinary_read (u := proj J K p j) h s a (w _ mj)
  have m := h.middle (Icc_subset_Icc_left (lt.trans v.inside.1).le mj)
  have b : M (Chord.image J K p j) = Chord.image J K p j := (o j m (.inr rfl)).self_of_nhdsWithin m
  rw [b] at e
  have g : M (Chord.image J K p i) = Chord.image J K p i := (o i mi (.inl e)).self_of_nhdsWithin mi
  rw [g] at e
  exact ⟨g,b,fun y => (v.clear _ mj).1 ((congrArg Prod.snd e).symm.trans (signed_plane y))⟩

theorem Recut.signed (v : Recut J K p L l t c r R)
    (h : PairFrame (Chord.image J K p) L l r R) (t0 : Target J K p L t R) (lt : l < t)
    (sg : SignedMiddle J K p .plane L l r R) : SignedMiddle J K p .plane L l c R := by
  intro δ pos
  obtain ⟨ε,pe,mg⟩ := v.margin t0 h.right.le
  obtain ⟨M,u,b,d⟩ := sg _ (lt_min pe pos)
  have margin (j) (mj : j ∈ Icc c r) : min ε δ + min ε δ < |ordinate J K p j| :=
    (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_lt (mg _ mj)
  have old : Ioo l c ⊆ Ioo l r := Ioo_subset_Ioo le_rfl v.inside.2
  have sub : Icc c r ⊆ Icc L R := (Icc_subset_Icc_left (lt.trans v.inside.1).le).trans h.middle
  refine ⟨M,⟨u.appr,fun x => (u.short x).trans_le (min_le_right _ _),u.fixed,?_,u.horiz,?_,u.thin⟩,
    ?_,fun _ i mi y => d rfl i mi ((min_le_right _ _).trans_lt y)⟩
  · intro s i mi mj
    have a : i ∈ Icc l c := closure_minimal Ioo_subset_Icc_self isClosed_Icc mi
    rcases closed_wings mj with g|g
    · obtain rfl := le_antisymm a.1 g.2
      have m := h.joints l (.inl rfl)
      exact u.lock s l m.1 m.2
    obtain rfl := le_antisymm g.1 a.2
    have m := left_mem_Icc.mpr v.inside.2
    exact (v.fixed margin h lt u.short d m (sub m) rfl).1
  · intro i mi j mj z y
    rcases v.next mj with g|g
    · exact u.remains i (old mi) j g z y
    exact v.fixed margin h lt u.short d g (h.pieces.first (old mi)) y
  intro i mi j mj z n
  rcases v.next mj with g|g
  · exact b _ (old mi) _ g z n
  have a : min ε δ < |ordinate J K p j| := by linarith only [margin j g,lt_min pe pos]
  exact ⟨d rfl i (h.pieces.first (old mi)) (by rwa [← z.on]),d rfl j (sub g) a⟩

end
end Tame.Level

end
