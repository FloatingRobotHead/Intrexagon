module

public import Intrexagon.TwoMoves
public import Intrexagon.GuardSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

def firstMoves (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (P Q : Set ℝ) (w k : ℝ) :=
  {i ∈ marked J K p m P Q | w < i ∨ ordinate J K p i ≠ k}

structure FrozenStage (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (M : Strip ≃ₜ Strip) (f : ℝ → Strip) (I P Q : Set ℝ)
    (F : Set Strip) (δ w k : ℝ) : Prop where
  move : Partial M f I P Q (firstMoves J K p m P Q w k) F δ
  freeze : ∀ i ∈ I, i ≤ w → ordinate J K p i = k → M (f i) = f i
  keep : KeepsOrder (Chord.image J K p) (M ∘ f) P Q

variable {a b c d p t k i j w δ L R : ℝ} {J : Camera} {K : Knot} {m : Mode}
  {D Q P I : Set ℝ} {f : ℝ → Strip} {F : Set Strip} {M : Strip ≃ₜ Strip}

theorem TerminalB.first_moves (B : TerminalB J K p m D b d)
    (r : Target J K p L t R) (v : Survey J K p t m) (lb : L ≤ b) (dr : d ≤ R)
    (a : ∀ x ∈ closure Q, x ∈ D ∧ x ∈ Icc L b)
    (op : ∀ x ∈ Q, x < b) (c : ∀ i ∈ P, i ∈ D ∧ i ∈ Ioc b R)
    (tk : Pieces (Chord.image J K p) I P Q) (s : LowerBy (Chord.image J K p) f I)
    (cf : IsClosed F) (pδ : 0 < δ) (away : ∀ i ∈ firstMoves J K p m P Q w (ordinate J K p b), f i ∉ F)
    (dw : d ≤ w) :
    ∃ M, FrozenStage J K p m M f I P Q F δ w (ordinate J K p b) := by
  let k := ordinate J K p b
  let S := firstMoves J K p m P Q w k
  let U := f '' frozenPrefix (Chord.image J K p) I w k
  have close : IsClosed (F ∪ U) := cf.union (tk.frozen s)
  have g := B.high_groups (S := S) r v lb dr a op c (fun _ mi => mi.1)
    (Or.inr fun _ mi e => dw.trans (mi.2.resolve_right (not_not.mpr e)).le) tk
  have sub : S ⊆ I := fun _ mi => tk.first mi.1.1.1
  have out (i) (mi : i ∈ S) : i ∉ closure Q ∧ f i ∉ F ∪ U := by
    refine ⟨fun e => (c _ mi.1.1.1).2.1.not_ge (a _ e).2.2,?_⟩
    rintro (z|⟨j,⟨mj,jw,y⟩,e⟩)
    · exact away _ mi z
    obtain rfl : j = i := (tk.lower s).inj mj (sub mi) e
    exact mi.2.elim jw.not_gt (fun n => n y)
  obtain ⟨M,h,keep⟩ := tk.strong_motion false s close pδ sub out g
  exact ⟨M,{ h with fixed := h.fixed.mono subset_union_left },
    fun i mi iw y => h.fixed (Or.inr ⟨i,⟨mi,iw,y⟩,rfl⟩),keep⟩

theorem weight_ne (s : Bool) : weight s ≠ 0 := by cases s <;> simp [weight]

theorem Bond.near_height (v : Bond J K p j i) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (i,j), alt J K p u.2 < alt J K p u.1 := by
  have a := (v.high.near tendsto_const_nhds tendsto_id).2.1
  have b := (v.low.near tendsto_const_nhds tendsto_id).2.1
  exact (b.comp (continuous_snd.tendsto (i,j))).eventually_lt
    (a.comp (continuous_fst.tendsto (i,j))) v.lt

theorem FrozenStage.order_at {s : Bool} (h : FrozenStage J K p m M f I P Q F δ w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (bond : Bond J K p j i) (early : ∀ᶠ v in 𝓝 i, v ∈ P → v ≤ w)
    (high : ∀ᶠ v in 𝓝 i, v ∈ P → 0 ≤ orients s (level J K p k) v)
    (low : ∀ᶠ v in 𝓝 j, v ∈ Q → orients s (level J K p k) v ≤ 0) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (i,j), v ∈ tests (M ∘ f) P Q →
      (-weight s) * (((M ∘ f) v.1).2.2 - ((M ∘ f) v.2).2.2) ≤ 0 := by
  filter_upwards [(early.and high).prod_nhds low,oriented_bound bond.high bond.low k s,
    bond.near_height] with v t a z q
  have mi := tk.first q.1
  have mj := tk.last q.2.1
  have x (i) (e : i ∈ I) : ((M ∘ f) i).2.1 = (proj J K p i).1 :=
    (h.move.horiz _ e).trans (congrArg Prod.fst (u.fixed e))
  have test : (v.1,v.2) ∈ tests (Chord.image J K p) P Q :=
    ⟨q.1,q.2.1,z,(x _ mi).symm.trans (q.2.2.2.trans (x _ mj))⟩
  have strict := h.keep _ _ test
  have bound := a (t.1.2 q.1) (t.2 q.2.1)
  rw [neg_mul,← mul_neg,neg_sub]
  apply weight_order (weight_ne s) strict.1 strict.2 bound.1
  intro eq
  have a1 : M (f v.1) = f v.1 := h.freeze _ mi (t.1.1 q.1) (bound.2 eq)
  have a2 : M (f v.2) = f v.2 := h.move.lock (subset_closure q.2.1)
  simp only [Function.comp_apply,a1,a2,u.fixed mi,u.fixed mj]
  exact eq

theorem Bond.of_lower (u : LowerBy (Chord.image J K p) f I)
    (mi : i ∈ I) (mj : j ∈ I) (hi : front J K p i) (hj : front J K p j)
    (lt : (f j).1 < (f i).1) (e : (f i).2 = (f j).2) : Bond J K p j i := by
  rw [u.fixed mi,u.fixed mj] at e
  exact ⟨hj,hi,e.symm,(u.before mj mi e.symm).mp lt⟩

theorem FrozenStage.survivor (h : FrozenStage J K p m M f I P Q F δ w k)
    (u : LowerBy (Chord.image J K p) f I) (tk : Pieces (Chord.image J K p) I P Q)
    (sg : Signed m k) (mi : i ∈ P) (mj : j ∈ Q)
    (hi : front J K p i) (hj : front J K p j) (y : ordinate J K p j = k)
    (lt : ((M ∘ f) j).1 < ((M ∘ f) i).1) (e : ((M ∘ f) i).2 = ((M ∘ f) j).2) :
    i ≤ w ∧ ordinate J K p i = k ∧ Bond J K p j i := by
  obtain ⟨_,_,l,a,n⟩ := h.move.original mi mj lt e
  have f0 := Bond.of_lower u (tk.first mi) (tk.last mj) hi hj l a
  have y0 := f0.on.symm.trans y
  have mark : i ∈ marked J K p m P Q :=
    ⟨⟨mi,j,mj,f0.lt,f0.same.symm⟩,y0.symm ▸ sg⟩
  exact ⟨le_of_not_gt (fun g => n ⟨mark,Or.inl g⟩),y0,f0⟩

def lowSet (J : Camera) (K : Knot) (p k w : ℝ) (P Q : Set ℝ) :=
  {j ∈ Q | ∃ i ∈ P, i ≤ w ∧ ordinate J K p i = k ∧ Bond J K p j i}

theorem low_prefix (z : w = R ∨ ordinate J K p w ≠ k)
    (pr : ∀ i ∈ P, i ≤ R) (iw : i ≤ w) (y : ordinate J K p i = k) :
    ∀ᶠ v in 𝓝 i, v ∈ P → v ≤ w := by
  rcases z with rfl|n
  · exact Eventually.of_forall pr
  have h := iw.lt_of_ne (by rintro rfl; exact n y)
  filter_upwards [Iio_mem_nhds h] with v e _
  exact le_of_lt e

end
end Tame.Level

end
