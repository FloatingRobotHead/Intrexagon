module

public import Tame.SixTimes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray
open Set
noncomputable section

variable {K : Knot}

private theorem bipartite_separation {P : Fin 6 → Space}
    (az : ¬ segment ℝ (P 0) (P 4) ⊆ range K.curve)
    (uv : ¬ segment ℝ (P 1) (P 2) ⊆ range K.curve)
    (uw : ¬ segment ℝ (P 1) (P 3) ⊆ range K.curve)
    (ud : ¬ segment ℝ (P 1) (P 5) ⊆ range K.curve)
    (vw : ¬ segment ℝ (P 2) (P 3) ⊆ range K.curve)
    (vd : ¬ segment ℝ (P 2) (P 5) ⊆ range K.curve)
    (wd : ¬ segment ℝ (P 3) (P 5) ⊆ range K.curve) :
    SeparatedTriples K P := by
  let side : Fin 6 → Bool := ![true,false,false,false,true,false]
  have forbidden : ∀ i j, i < j → side i = side j →
      (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 5) ∨
      (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 5) ∨ (i = 3 ∧ j = 5) := by
    unfold side
    decide
  have forward (i j) (lt : i < j) (seg : segment ℝ (P i) (P j) ⊆ range K.curve) :
      side i ≠ side j := by
    intro eq
    rcases forbidden i j lt eq with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    exacts [az seg, uv seg, uw seg, ud seg, vw seg, vd seg, wd seg]
  have opposite (i j : Fin 6) (ne : i ≠ j) (seg : segment ℝ (P i) (P j) ⊆ range K.curve) :
      side i ≠ side j := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact forward i j lt seg
    rw [segment_symm] at seg
    exact (forward j i lt seg).symm
  have two : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  rintro i j k ij ik jk ⟨a,b,c⟩
  exact two _ _ _ (opposite i j ij a) (opposite i k ik b) (opposite j k jk c)

variable {τ : ℝ} {z : Base τ} {a b : Time} {r s : ℝ}

theorem Straight.negative_station (q : Straight K z a b r s) {h : Time} {l : LineParam}
    (onW : second K z ∈ through K l) (zeroA : increase K l z.1 h = 0) :
    ∃ x : ℝ, x < 0 ∧ secant K z x = travel K (z,h) := by
  obtain ⟨c,hc,eq⟩ := q.positive_scalar onW zeroA
  have hp := norm_pos_iff.mpr (secant_nonzero K q.positive z)
  refine ⟨-(c * ‖second K z - first K z‖), neg_neg_of_pos (mul_pos hc hp), ?_⟩
  rw [secant, direction, smul_smul, neg_mul,
      mul_inv_cancel_right₀ hp.ne',neg_smul,← eq]
  abel

theorem Straight.long_separate (q : Straight K z a b r s) {h j : Time} {l : LineParam}
    (onW : second K z ∈ through K l)
    (zeroA : increase K l z.1 h = 0)
    (zeroW : increase K l (z.1.val + z.2.val) j = 0) :
    SeparatedTriples K (K.curve ∘ Split.six z a b h j) := by
  obtain ⟨x,hx,ex⟩ := q.negative_station (h := h) (l := l) onW zeroA
  obtain ⟨uv,ud⟩ := q.barriers hx.le ex
  obtain ⟨ha,jb⟩ := q.split_order (l := l) (h := h.val) (k := j.val) zeroA zeroW
  obtain ⟨av,ad⟩ := q.front_barriers
  obtain ⟨wv,wd⟩ := q.rear_barriers
  rw [segment_symm] at wv
  have az := no_interleaved_chord (K := K)
    (x := z.1.val) (a := z.1.val+a.val)
    (y := z.1.val+z.2.val+j.val) (b := z.1.val+b.val)
    (by linarith only [q.firstGap]) (by linarith only [q.secondGap,j.property.1])
    (by linarith only [jb]) (by linarith only [q.fourthGap])
    av ad
  have uw := no_interleaved_chord (K := K)
    (x := z.1.val+h.val) (a := z.1.val+a.val)
    (y := z.1.val+z.2.val) (b := z.1.val+b.val)
    (by linarith only [ha]) (by linarith only [q.secondGap]) (by linarith only [q.thirdGap])
    (by linarith only [q.fourthGap,h.property.1]) uv ud
  exact bipartite_separation az uv uw ud wv q.hit_gap wd

end
end Tame.Ray

end
