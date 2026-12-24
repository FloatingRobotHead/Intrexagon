module

public import Intrexagon.Twice
public import Intrexagon.ChordModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Block
open Placed Minor Matrix Filter Topology Set
noncomputable section

def model (a b c d u A B D : ℝ) : Rows :=
  ![mark 1 a A,mark 1 a B,mark 0 b 0,mark (1+u) c 0,mark 0 d D,eye]

def gap (a c d u : ℝ) := c-a + u*(d-a)
def width (b d u : ℝ) := (1+u)*(b-d)

set_option maxHeartbeats 1000000 in
theorem expansion (a b c d u A B D : ℝ) :
    minors (model a b c d u A B D) =
    (B + (B-D)*u, D*u-A*(1+u), (B-A)*gap a c d u, D*(1+u),
      B*(1+u), D, (B-D)*width b d u-D*gap a c d u+D*(b-d), A*(1+u), B-A) := by
  simp [minors,base,model,four,eye_areas,four_marks,gap,width]
  repeat' apply And.intro
  all_goals ring

variable {a b c d u : ℝ}

theorem test (pos : 0 < u) (db : d < b) (pg : 0 < gap a c d u) :
    ∃ A B D : ℝ, 0 < D ∧ Test (model a b c d u A B D) := by
  let D := 2+u
  have db₀ := sub_pos.mpr db
  have pw : 0 < width b d u := mul_pos (by positivity) db₀
  have pd : 0 < D := by unfold D; positivity
  let B := D + D*gap a c d u/width b d u
  have bd : 0 < B-D := by
    rw [show B-D = D*gap a c d u/width b d u from add_sub_cancel_left _ _]
    exact div_pos (mul_pos pd pg) pw
  have h := sub_pos.mp bd
  have pb := pd.trans h
  have du := sub_pos.mpr ((lt_add_of_pos_left u zero_lt_two).trans h)
  have r : (B-D)*width b d u = D*gap a c d u := by
    rw [show B-D = D*gap a c d u/width b d u from add_sub_cancel_left _ _,
      div_mul_cancel₀ _ pw.ne']
  have eq : D*u-u*(1+u) = u := by unfold D; ring
  have e := expansion a b c d u u B D
  rw [r,sub_self,zero_add,eq] at e
  refine ⟨u,B,D,pd,?_⟩
  apply test_expansion 1 e <;> rw [one_mul] <;> positivity

theorem inscribed {J : Camera} {K : Knot} {p i j k l : ℝ}
    (ij : i < j) (jk : j < k) (kl : k < l) (lp : l < p) (pi : p < i+1)
    (ha : AtPlane J K p i 1 a) (hb : AtPlane J K p j 0 b)
    (hc : AtPlane J K p k (1+u) c) (hd : AtPlane J K p l 0 d)
    (pos : 0 < u) (db : d < b) (pg : 0 < gap a c d u)
    (osc : Oscillates (signal J K p) i) (pl : Plus (signal J K p) l) :
    Minor.HasCertificate K := by
  obtain ⟨A,B,D,pd,t⟩ := test pos db pg
  obtain ⟨v,hv,pair⟩ := ha.pair (osc.twice (continuous_signal J K p)
    (a⁻¹*A) (a⁻¹*B))
  exact pair.inscribed ij jk kl lp pi ((hb.reach (Can.zero _ _)).reindex hv)
    ((hc.reach (Can.zero _ _)).reindex hv) ((hd.reach (pl.can pd)).reindex hv)
    (fun i => J.view (v i)) t

end
end Tame.Block

end
