module

public import Intrexagon.OrdinaryHalf

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Placed Support Flow Turn Stack
noncomputable section

inductive CutSource (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (A b C : ℝ) : Set ℝ → Set ℝ → Prop
  | forward {a} : a ∈ Ico A b → TerminalF J K p m (Icc A C) a b →
      CutSource J K p m A b C (Ico A b) (Ioc b C)
  | backward {d D} : d ∈ Ioc b C → TerminalB J K p m D b d →
      Ico A C ⊆ D → (C ∈ D ∨ ordinate J K p C = 0) →
      CutSource J K p m A b C (Ioc b C) (Ico A b)
  | ordinary : m = .plane → OrdinaryCut J K p A b C →
      CutSource J K p m A b C (Ico A b) (Ioc b C)

def EndRoom (f : ℝ → Strip) (P Q : Set ℝ) (b : ℝ) (F : Set Strip) :=
  (∀ i ∈ P, f i ∈ F → (f i).2 = (f b).2 → (f i).1 ≤ (f b).1) ∧
  (∀ j ∈ Q, f j ∈ F → (f j).2 = (f b).2 → (f b).1 ≤ (f j).1)

structure SignedCut (J : Camera) (K : Knot) (p : ℝ) (m : Mode)
    (A b C : ℝ) (P Q : Set ℝ) (f : ℝ → Strip) (F : Set Strip) : Prop where
  source : CutSource J K p m A b C P Q
  room : EndRoom f P Q b F
  motion : ClearsSigned J K p m f (Icc A C) P Q F

variable {p t b d i j A C L R ε : ℝ} {J : Camera} {K : Knot} {m : Mode} {P Q D : Set ℝ}
  {f : ℝ → Strip}

theorem CutSource.order (h : CutSource J K p m A b C P Q) :
    (P = Ico A b ∧ Q = Ioc b C) ∨ (P = Ioc b C ∧ Q = Ico A b) := by
  cases h <;> simp

theorem CutSource.weak (h : CutSource J K p m A b C P Q)
    (r : Target J K p L t R) (v : Survey J K p t m) (la : L ≤ A) (cr : C ≤ R)
    (mi : i ∈ P) (mj : j ∈ Q) (g : Bond J K p j i) (ns : ¬ Signed m (ordinate J K p i)) :
    ¬ OrdinaryFull J K p j i := by
  cases h with
  | forward ma z =>
    exact (z.deficient r v ⟨mi.1,(mi.2.trans mj.1).le.trans mj.2⟩
      ⟨mi.1.trans (mi.2.trans mj.1).le,mj.2⟩ (la.trans ma.1) (la.trans mi.1)
      mi.2 mj.1 (mj.2.trans cr)).weak g
  | @backward d D md z sub last =>
    have ai := mj.1.trans (mj.2.trans mi.1).le
    have inc : i ∈ D := by
      rcases mi.2.lt_or_eq with l|rfl
      · exact sub ⟨ai,l⟩
      exact last.resolve_right (fun y => ns (Or.inl y))
    exact (z.deficient r v (sub ⟨mj.1,(mj.2.trans mi.1).trans_le mi.2⟩) inc
      (la.trans mj.1) mj.2 mi.1 (mi.2.trans cr) (md.2.trans cr)).weak g
  | ordinary e z =>
    subst m
    exact z.weak (Ico_subset_Icc_self mi) (Ioc_subset_Icc_self mj) g
      (fun y => ns (Or.inl y))

theorem Parted.room_left (u : Parted J K p L t R ε f) (hb : b ∈ Ioo L t) :
    EndRoom f (Ico L b) (Ioc b t) b abovePlane := by
  refine ⟨fun i mi e _ => ((u.split.below i ⟨mi.1,mi.2.trans hb.2⟩).not_ge e).elim,?_⟩
  exact fun _ _ e _ => (u.split.below b ⟨hb.1.le,hb.2⟩).le.trans e

theorem Parted.room_right (u : Parted J K p L t R ε f) (hb : b ∈ Ioo t R) :
    EndRoom f (Ico t b) (Ioc b R) b belowPlane := by
  refine ⟨fun _ _ e _ => le_trans e (u.split.above b ⟨hb.1,hb.2.le⟩).le,?_⟩
  exact fun i mi e _ => ((u.split.above i ⟨hb.1.trans mi.1,mi.2⟩).not_ge e).elim

theorem Parted.reverse_left (u : Parted J K p L t R ε f) (hb : b ∈ Ioo L t)
    (n : (f b).2 ≠ (f t).2) : EndRoom f (Ioc b t) (Ico L b) b abovePlane := by
  refine ⟨?_,fun i mi e _ => ((u.split.below i ⟨mi.1,mi.2.trans hb.2⟩).not_ge e).elim⟩
  intro i mi e eq
  rcases mi.2.lt_or_eq with it|rfl
  · exact ((u.split.below i ⟨(hb.1.trans mi.1).le,it⟩).not_ge e).elim
  exact (n eq.symm).elim

theorem Parted.reverse_right (u : Parted J K p L t R ε f) (hb : b ∈ Ioo t R)
    (n : (f b).2 ≠ (f t).2) : EndRoom f (Ioc b R) (Ico t b) b belowPlane := by
  refine ⟨fun i mi e _ => ((u.split.above i ⟨hb.1.trans mi.1,mi.2⟩).not_ge e).elim,?_⟩
  intro i mi e eq
  rcases mi.1.lt_or_eq with it|rfl
  · exact ((u.split.above i ⟨it,(mi.2.trans hb.2).le⟩).not_ge e).elim
  exact (n eq.symm).elim

end
end Tame.Level

end
