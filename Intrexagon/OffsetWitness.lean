module

public import Intrexagon.ShiftPartners

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Chord Support Placed
noncomputable section

structure OffsetWitness (J : Camera) (K : Knot) (p a c k i x j : ℝ) : Prop where
  order : Ordered a i c j p
  ix : i < x
  xc : x < c
  live : front J K p x
  bond : Bond J K p j i
  height : ordinate J K p i = k
  direction : Allowed (level J K p k) j i (ordinate J K p x - k)
  off : Chord.t (proj J K p i) (proj J K p x) (proj J K p c) ≠ 0

variable {J : Camera} {K : Knot} {p t a b c d i j u k x q : ℝ} {s : Bool}
  {W X Y : Pt}

theorem same_on_line (w : Chord.t W X Y = 0) (e : X.2 = W.2) (ne : W.2 ≠ Y.2) :
    X = W := by
  refine Prod.ext ?_ e
  simp only [Chord.t,det,Prod.fst_sub,Prod.snd_sub,e] at w
  rw [sub_eq_zero,mul_comm (W.1-Y.1)] at w
  exact sub_left_injective (mul_left_cancel₀ (sub_ne_zero.mpr ne) w.symm)

theorem off_after (w : Chord.t W X Y = 0) (ne : X.2 ≠ Y.2) (h : x ≠ W.1) :
    Chord.t (x,W.2) X Y ≠ 0 := by
  intro col
  have e : det ((x,W.2)-W) (X-Y) = 0 := by rw [det_sub_base _ _ Y]; exact sub_eq_zero.mpr (col.trans w.symm)
  exact mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr ne) (by simpa [det] using e)

theorem allowed_excursion (f : front J K p x) (pos : 0 < orients s (level J K p k) x)
    (v : Far (orients s (level J K p k)) j i) :
    Allowed (level J K p k) j i (ordinate J K p x - k) := by
  have w : alt J K p x * level J K p k x = ordinate J K p x - k := f.vertical k
  rw [← w]
  cases s with
  | true => exact Or.inl ⟨mul_pos f.pos pos,v⟩
  | false =>
    have n : level J K p k x < 0 := by simpa [orients] using pos
    exact Or.inr ⟨mul_neg_of_pos_of_neg f.pos n,v⟩

theorem mark_on {y z : ℝ} (m : AtPlane (layer J k) K p i y z) :
    front J K p i ∧ alt J K p i = z ∧ proj J K p i = (y,k) := by
  have f : front J K p i := on_front (J := layer J k) m
  have e := on_proj m
  rw [f.layer_proj] at e
  refine ⟨f,on_alt (J := layer J k) m,Prod.ext ?_ ((f.level_iff (k := k)).mp m.level)⟩
  simpa using congrArg Prod.fst e

theorem Interlace.rematch (w : Interlace J K p a b c d)
    (v : Chosen (layer J k) K p t) (y : ordinate J K p b = k)
    (mq : q ∈ Ioo b c) (e : proj J K p q = proj J K p b)
    (listed : q ∈ Support.listed (level J K p k))
    (all : ∀ i ∈ Icc b q, level J K p k i = 0)
    (sign : Far (orients s (level J K p k)) d b)
    (mx : x ∈ Ioo b c) (pos : 0 < orients s (level J K p k) x)
    (ne : ordinate J K p x ≠ ordinate J K p c)
    (col : Chord.t (proj J K p b) (proj J K p x) (proj J K p c) = 0) :
    ∃ i x j, OffsetWitness J K p a c k i x j := by
  obtain ⟨ab,bc,cd,dp,pa⟩ := w.order
  have fq := w.inside q ⟨ab.trans mq.1,mq.2⟩
  have eq := fq.mark ((congrArg Prod.snd e).trans y)
  rw [e] at eq
  obtain ⟨md,mb⟩ := w.second.level_marks y
  have qb := (v.faithful.distinct mb eq mq.1 (by linarith only [mq.2,cd,dp,pa,ab])).symm
  have qd := v.faithful.distinct eq md (mq.2.trans cd)
    (by linarith only [ab,mq.1,dp,pa])
  obtain ⟨i,⟨ai,ix⟩,j,⟨cj,jp⟩,u,nu,r,h,hr,A,B,plus⟩ :=
    v.clean.rematch eq mb md qb qd w.second.lt (Or.inr (Or.inr listed)) mq.1 all sign
      (Ioo_mem_nhds ab mx.1) (Ioo_mem_nhds cd dp)
  obtain ⟨fi,zi,pi⟩ := mark_on A
  obtain ⟨fj,zj,pj⟩ := mark_on B
  have fx := w.inside x ⟨ab.trans mx.1,mx.2⟩
  refine ⟨i,x,j,⟨ai,ix.trans mx.2,cj,jp,pa⟩,ix,mx.2,fx,⟨fj,fi,pj.trans pi.symm,?_⟩,
    by rw [ordinate,pi],allowed_excursion fx pos (Or.inl plus),?_⟩
  · rwa [zi,zj]
  rw [pi,← y]
  exact off_after col ne nu

end
end Tame.Level

end
