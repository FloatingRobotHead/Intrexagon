module

public import MarkerRates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology

def Paired (h : ℝ → ℝ) (d e f g t : ℝ) : Prop :=
  (((∃ᶠ x in 𝓝 f, d < h x) ∨ (∃ᶠ x in 𝓝 g, d < h x)) ∧
    ((∃ᶠ x in 𝓝 e, d < h x) ∨ (∃ᶠ x in 𝓝 t, d < h x))) ∨
  ((∃ᶠ x in 𝓝 e, h x < d) ∧ (∃ᶠ x in 𝓝 t, d < h x))

theorem Paired.partner {h : ℝ → ℝ} {d e f g t : ℝ} (p : Paired h d e f g t)
    (b : Bool) : Partner b h d e f g t := by
  cases b
  · rcases p with ⟨_,pe|pt⟩ | ⟨_,pt⟩
    · exact Or.inl pe
    all_goals exact Or.inr (Or.inr (Or.inr pt))
  · rcases p with ⟨pf|pg,_⟩ | ⟨ne,_⟩
    · exact Or.inr (Or.inl pf)
    · exact Or.inr (Or.inr (Or.inl pg))
    · exact Or.inl ne

open Available in
theorem Paired.balance {h : ℝ → ℝ} {d e f g t : ℝ} (p : Paired h d e f g t)
    {v u : Coeff} (core : markerCore v u) :
    ∃ E F G T : ℝ,
      Available h d e E ∧ Available h d f F ∧ Available h d g G ∧ Available h d t T ∧
      rate E F G u = T ∧ 0 < rate E F G v := by
  obtain ⟨⟨r,s,c⟩,⟨z,w,a⟩,zw,wa⟩ := core
  rcases p with ⟨pf | pg,pe | pt⟩ | ⟨ne,pt⟩
  · refine ⟨_,_,0,0,up pe w,up pf a,stay g,stay t,?_,?_⟩
    · simp [rate,mul_comm]
    simpa only [rate,mul_zero,zero_add,sub_pos] using wa
  · exact ⟨0,1,0,_,stay e,up pf zero_lt_one,stay g,up pt w,
      by simp [rate],by simpa [rate] using s⟩
  · refine ⟨_,0,_,0,up pe z,stay f,up pg a,stay t,?_,?_⟩
    · simp [rate,mul_comm]
    simp only [rate,mul_zero,add_zero,sub_pos]
    apply (mul_lt_mul_iff_right₀ w).mp
    linarith only [mul_lt_mul_of_pos_right wa z,mul_lt_mul_of_pos_right zw a]
  · exact ⟨0,0,1,_,stay e,stay f,up pg zero_lt_one,up pt z,
      by simp [rate],by simpa [rate] using r⟩
  exact ⟨-1,0,0,_,down ne,stay f,stay g,up pt a,by simp [rate],by simpa [rate] using c⟩

end Tame.Triangle

end
