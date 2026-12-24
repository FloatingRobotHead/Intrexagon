module

public import Intrexagon.Crossing
public import Mathlib.Topology.Baire.BaireMeasurable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Filter Topology Set Placed
noncomputable section

def Knot.back (K : Knot) : Knot where
  curve t := K.curve (-t)
  periodic t := by dsimp only; rw [neg_add,← sub_eq_add_neg,K.periodic.sub_eq]
  continuous := K.continuous.comp continuous_neg
  embedded := by
    rintro x ⟨hx,xl⟩ y ⟨hy,yl⟩ eq
    rcases lt_trichotomy x y with l|e|r
    · exact (Ray.knot_distinct K (neg_lt_neg l) (by linarith) eq.symm).elim
    · exact e
    · exact (Ray.knot_distinct K (neg_lt_neg r) (by linarith) eq).elim

variable {K : Knot} {C : Set ℝ}

theorem Minor.HasCertificate.back (h : Minor.HasCertificate K.back) : Minor.HasCertificate K := by
  obtain ⟨t,s,mem,hex⟩ := h
  apply Minor.of_cyclic K (fun i => -t i.rev)
  · exact fun _ _ lt => neg_lt_neg (s (Fin.rev_lt_rev.mpr lt))
  · change -(t 0) < -(t 5) + 1
    linarith only [(mem 0).1,(mem 5).2]
  have rev : ∀ i : Fin 6, i.rev = -(i+1) := by decide
  simpa only [Function.comp_def,Knot.back,rev] using hex.reverse.rotate 1

def revSet (C : Set ℝ) := (Homeomorph.neg ℝ) '' C

namespace Support

def backwards (t : ℝ) := -1 - t

theorem back_order : StrictAnti backwards := fun _ _ h => sub_lt_sub_left h _

theorem back_add_one (x : ℝ) : backwards x + 1 = -x := by
  rw [backwards,sub_add_eq_add_sub,neg_add_cancel,zero_sub]

theorem back_lt_neg {t p : ℝ} : backwards t < -p ↔ p < t+1 := by
  rw [backwards,sub_eq_add_neg,← neg_add,neg_lt_neg_iff,add_comm]

theorem neg_lt_back_add {p t : ℝ} : -p < backwards t + 1 ↔ t < p := by
  rw [back_add_one,neg_lt_neg_iff]

theorem back_span {a b : ℝ} : backwards a < backwards b + 1 ↔ b < a + 1 := by
  rw [back_add_one,back_lt_neg]

theorem back_cont : Continuous backwards := continuous_const.sub continuous_id

theorem back_ray (K : Knot) (p t : ℝ) : ray K.back (-p) (backwards t) = ray K p t := by
  simp [ray,Knot.back,backwards,K.periodic t]

theorem back_signal (J : Camera) (K : Knot) (p t : ℝ) :
    signal J K.back (-p) (backwards t) = signal J K p t := by
  simp [signal,back_ray]

variable {J : Camera} {p t x a i j k l : ℝ}

theorem back_on (h : AtPlane J K p t x a) : AtPlane J K.back (-p) (backwards t) x a :=
  ⟨h.height,by rw [back_ray]; exact h.denom,by rw [back_ray]; exact h.horiz,
    by rw [back_signal]; exact h.level⟩

theorem Ordered.reversed (o : Ordered a b c d p) :
    Ordered (backwards d) (backwards c) (backwards b) (backwards a) (-p) := by
  obtain ⟨ab,bc,cd,dp,pa⟩ := o
  exact ⟨back_order cd,back_order bc,back_order ab,back_lt_neg.mpr pa,neg_lt_back_add.mpr dp⟩

theorem Linked.back (z : Linked J K i j k l p) :
    Linked J K.back (backwards l) (backwards k) (backwards j) (backwards i) (-p) := by
  obtain ⟨o,x,y,a,b,c,d,ai,bj,ck,dl,ac,db⟩ := z
  exact ⟨o.reversed,y,x,d,c,b,a,back_on dl,back_on ck,back_on bj,back_on ai,db,ac⟩

theorem back_plus (h : Plus (signal J K p) t) :
    Plus (signal J K.back (-p)) (backwards t) := by
  apply (back_cont.tendsto t).frequently
  simpa [Plus,back_signal] using h

theorem back_minus (h : Minus (signal J K p) t) :
    Minus (signal J K.back (-p)) (backwards t) := by
  apply (back_cont.tendsto t).frequently
  simpa [Minus,back_signal] using h

end Support
end
end Tame

end
