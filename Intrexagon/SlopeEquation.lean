module

public import Intrexagon.TwoVariableIVT
public import Intrexagon.TwoDirections

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

def equation (J : Camera) (K : Knot) (p c x k u v : ℝ) :=
  (signed J K p x u - k * signal J K p u) *
    (J.L (ray K p c) - J.L (ray K p v)) +
    signed J K p x v * (J.L (ray K p u) - J.L (ray K p c))

variable {J : Camera} {K : Knot} {p a c x y z u v t : ℝ}

theorem continuous_equation (J : Camera) (K : Knot) (p c x k : ℝ) :
    (∀ v, Continuous (fun u => equation J K p c x k u v)) ∧
    (∀ u, Continuous (equation J K p c x k u)) := by
  have d : Continuous (ray K p) := K.continuous.sub continuous_const
  have g : Continuous (signal J K p) := continuous_signal J K p
  constructor <;> intro i <;> unfold equation signed <;> fun_prop

theorem at_mark (m : AtPlane J K p a x y) (c k v : ℝ) :
    equation J K p c x k a v = signed J K p x v * (J.L (ray K p a)-J.L (ray K p c)) := by
  simp [equation,on_line m,m.level]

theorem at_view (m : signal J K p u = 0) (c x k : ℝ) :
    equation J K p c x k u p = signed J K p x u * J.L (ray K p c) := by
  simp [equation,m,signed,ray]

theorem across_level (gv : signal J K p v = 0) (i) :
    signal J K v i = signal J K p i := by
  change J.Y (ray K v i) = _
  rw [Horizontal.change_origin K p,map_sub,show J.Y (ray K p v) = 0 from gv,sub_zero]
  rfl

theorem equation_sound {k : ℝ} (m : AtPlane J K p c x z)
    (gv : signal J K p v = 0) (hu : front J K v u) (hc : front J K v c)
    (eq : equation J K p c x k u v = 0) :
    (proj J K v u).1 - k*(proj J K v u).2 = (proj J K v c).1 ∧
      (proj J K v c).2 = 0 := by
  have yc : J.Y (ray K v c) = 0 := (across_level gv c).trans m.level
  have yu : J.Y (ray K v u) = signal J K p u := across_level gv u
  have xc : J.X (ray K p c) = x * J.L (ray K p c) := sub_eq_zero.mp (on_line m)
  constructor
  · have nu : J.L (ray K v u) ≠ 0 := ne_of_gt hu
    have nc : J.L (ray K v c) ≠ 0 := ne_of_gt hc
    change (J.L (ray K v u))⁻¹ * J.X (ray K v u) - k*((J.L (ray K v u))⁻¹ *
      J.Y (ray K v u)) = (J.L (ray K v c))⁻¹ * J.X (ray K v c)
    rw [yu,mul_left_comm k,← mul_sub,← div_eq_inv_mul,← div_eq_inv_mul,div_eq_div_iff nu nc]
    rw [Horizontal.change_origin K p v u,Horizontal.change_origin K p v c,
      map_sub,map_sub,map_sub,map_sub,xc]
    unfold equation signed at eq
    linear_combination eq
  simp [proj,yc]

theorem separated_depth (m : AtPlane J K p a x y) (n : AtPlane J K p c x z)
    (ne : y ≠ z) : J.L (ray K p a) - J.L (ray K p c) ≠ 0 := by
  intro eq
  apply ne
  apply mul_right_cancel₀ (positive n).ne'
  rw [← sub_eq_zero.mp eq,m.denom,sub_eq_zero.mp eq,n.denom]

theorem slope_near (h : Chosen J K p t) (m : AtPlane J K p a x y)
    (n : AtPlane J K p c x z) (ne : y ≠ z)
    {P : ℝ → Prop} (preserve : ∀ u ∈ keep (signal J K p) a, Approaches P u)
    (k : ℝ) :
    ∃ᶠ w : ℝ × ℝ in 𝓝 (a,p), P w.1 ∧ equation J K p c x k w.1 w.2 = 0 := by
  have md (u) : keep (signal J K p) u ∈ catalog (signal J K p) t :=
    Or.inl (mem_range_self _)
  have ma : a ∈ keep (signal J K p) a := ⟨m.level,id,id⟩
  have pp : p ∈ keep (signal J K p) p := ⟨h.flat.self_of_nhds,id,id⟩
  have sep : (J.L ∘ K.curve) a ≠ (J.L ∘ K.curve) p := by
    intro eq
    have live := positive m
    simp only [ray,map_sub,show J.L (K.curve a) = J.L (K.curve p) from eq,
      sub_self,lt_self_iff_false] at live
  have po : value (J.X ∘ K.curve) (J.L ∘ K.curve) (through J K p x) p = 0 := by
    simp [through_apply,signed,ray]
  have eq := (through_apply J K p x a).trans (on_line m)
  have nz := separated_depth m n ne
  obtain ⟨first,second⟩ := continuous_equation J K p c x k
  refine solve_near first second (preserve a ma) ?_ ?_
  · apply (h.near x).mono
    intro v off
    rw [at_mark m]
    exact mul_ne_zero off nz
  have var := Clean.one h.clean (md a) (md p) po sep ma pp eq po
  simp only [Varies,through_apply] at var
  rcases var with mark|viewer
  · right
    constructor
    · apply mark.1.mono
      rintro u ⟨hu,lo⟩
      refine ⟨preserve u hu,?_⟩
      simp only [at_view hu.1]
      exact mul_neg_of_neg_of_pos lo (positive n)
    apply mark.2.mono
    rintro u ⟨hu,hi⟩
    refine ⟨preserve u hu,?_⟩
    simp only [at_view hu.1]
    exact mul_pos hi (positive n)
  left
  rcases nz.lt_or_gt with lo|hi
  · constructor
    · exact viewer.2.mono fun u r => by
        rw [at_mark m]
        exact mul_neg_of_pos_of_neg r.2 lo
    exact viewer.1.mono fun u r => by
      rw [at_mark m]
      exact mul_pos_of_neg_of_neg r.2 lo
  constructor
  · exact viewer.1.mono fun u r => by
      rw [at_mark m]
      exact mul_neg_of_neg_of_pos r.2 hi
  exact viewer.2.mono fun u r => by
    rw [at_mark m]
    exact mul_pos r.2 hi

end
end Tame.Chord

end
