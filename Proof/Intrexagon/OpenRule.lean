module

public import Intrexagon.SignEnd

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c i j k x y z L l r R : ℝ} {m : Mode}
  {f g : ℝ → Strip} {P Q D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}

def OpenRule (J : Camera) (K : Knot) (p k : ℝ) (P Q : Set ℝ) (s : Bool) : Prop :=
  ∀ i ∈ P, ∀ j ∈ Q, Bond J K p j i → ordinate J K p i = k → ¬ Access J K p k s j i

def Stalls (h : ℝ → ℝ) (P : Set ℝ) (s : Bool) (i : ℝ) (w : ℝ) :=
  i ∈ pins h w ∧ Facing (orients (!s) h) P i ∧ ¬ Facing (orients s h) P i

def FlexibleAt (J : Camera) (K : Knot) (p k i : ℝ) :=
  Tame.Level.Free (layer J k) K p i (proj J K p i).1 (alt J K p i)

theorem OpenRule.shrink {P' Q'} (u : OpenRule J K p k P Q s) (a : P' ⊆ P) (b : Q' ⊆ Q) :
    OpenRule J K p k P' Q' s :=
  fun _ e _ z => u _ (a e) _ (b z)

theorem OpenRule.combine (u : OpenRule J K p k P Q s) (v : OpenRule J K p k P D s) :
    OpenRule J K p k P (Q ∪ D) s :=
  fun i e j z => z.elim (u i e j) (v i e j)

theorem OpenRule.low (u : OpenRule J K p k P Q s) (mi : i ∈ P) (mj : j ∈ Q)
    (b : Bond J K p j i) (e : ordinate J K p i = k)
    (n : ¬ LowSafe J K p k P j s) :
    ∃ c ∈ closure P, c ∉ P ∧ Bond J K p j c ∧ Facing (orients (!s) (level J K p k)) P c := by
  unfold LowSafe at n
  push Not at n
  obtain ⟨c,mc,q,g⟩ := n
  have f := g (not_or.mp (u _ mi _ mj b e)).1
  refine ⟨c,mc,?_,q,f⟩
  intro z
  have r := (not_or.mp (u _ z _ mj q (q.on.symm.trans (b.on.trans e)))).2
  exact r (by simpa only [orients_not,plus_neg] using f.plus)

theorem OpenRule.high (u : OpenRule J K p k P Q s) (mi : i ∈ P) (mj : j ∈ Q)
    (b : Bond J K p j i) (e : ordinate J K p i = k)
    (n : ¬ HighSafe J K p k Q i s) :
    ∃ c ∈ closure Q, c ∉ Q ∧ Bond J K p c i ∧ Facing (orients s (level J K p k)) Q c := by
  unfold HighSafe at n
  push Not at n
  obtain ⟨c,mc,q,g⟩ := n
  have f := g (not_or.mp (u _ mi _ mj b e)).2
  exact ⟨c,mc,fun z => (not_or.mp (u _ mi _ z q e)).1 f.plus,q,f⟩

theorem middle_boundary (m : c ∈ closure (Ioo l r)) (n : c ∉ Ioo l r) :
    c ∈ ({l,r} : Set ℝ) := by
  obtain ⟨a,b⟩ := closure_minimal Ioo_subset_Icc_self isClosed_Icc m
  exact a.eq_or_lt.elim (fun z => Or.inl z.symm)
    (fun u => Or.inr (mem_singleton_iff.mpr (b.eq_or_lt.resolve_right fun v => n ⟨u,v⟩)))

theorem outer_boundary (m : c ∈ closure (wings L l r R)) (n : c ∉ wings L l r R) :
    c ∈ ({l,r} : Set ℝ) := by
  rcases closed_wings m with a|a
  · exact Or.inl (a.2.eq_or_lt.resolve_right fun z => n (Or.inl ⟨a.1,z⟩))
  exact Or.inr (mem_singleton_iff.mpr
    (a.1.eq_or_lt.resolve_right fun z => n (Or.inr ⟨z,a.2⟩)).symm)

theorem mark_at_level (a : AtPlane (layer J k) K p i x y) :
    front J K p i ∧ proj J K p i = (x,k) ∧ alt J K p i = y := by
  have v : front J K p i := on_front (J := layer J k) a
  have x0 := congrArg Prod.fst (on_proj a)
  exact ⟨v,Prod.ext x0 (v.level_iff.mp a.level),on_alt (J := layer J k) a⟩

theorem markers_bond (a : AtPlane (layer J k) K p i x y)
    (b : AtPlane (layer J k) K p j x z) (lt : y < z) :
    Bond J K p i j ∧ ordinate J K p j = k := by
  obtain ⟨f,e,r⟩ := mark_at_level a
  obtain ⟨g,o,t⟩ := mark_at_level b
  exact ⟨⟨f,g,e.trans o.symm,by rwa [r,t]⟩,congrArg Prod.snd o⟩

end
end Tame.Level

end
