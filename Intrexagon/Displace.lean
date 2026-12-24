module

public import Intrexagon.Approach
public import Intrexagon.Placed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Placed
open Filter Topology Set
noncomputable section

def Available₁ (g : ℝ → ℝ) (A B C D : ℝ) :=
  (Plus g D ∨ Minus g B) ∧ (Plus g A ∨ Minus g C)

def Available₂ (g : ℝ → ℝ) (A B C D : ℝ) :=
  (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨ (Minus g B ∧ (Minus g A ∨ Plus g C))

def Moves (g : ℝ → ℝ) (A B C D α β γ ν : ℝ) :=
  Can g A α ∧ Can g B β ∧ Can g C γ ∧ Can g D ν

variable {θ ρ a b c d u A B C D : ℝ} {g : ℝ → ℝ}

private theorem solve (p : Setup θ ρ a b c d) (pu : 0 < 1-ρ+(1-θ)*u)
    (h : (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨
      (Minus g B ∧ (Can g A u ∨ Can g C (-u)))) :
    ∃ α β γ ν, Moves g A B C D α β γ ν ∧
      β < interp θ γ ν ∧ α - interp ρ γ ν = u * (interp θ γ ν - β) := by
  have pθ := p.left
  have pρ := pθ.trans p.mid
  have dθ := sub_pos.mpr (p.mid.trans p.right)
  have pv : 0 < ρ+θ*u := by
    apply pos_of_mul_pos_right _ dθ.le
    linarith only [mul_pos pθ pu,p.mid]
  rcases h with ⟨pd,pa|mc⟩|⟨mb,ca|cc⟩
  · refine ⟨1-ρ+(1-θ)*u,0,0,1,
      ⟨pa.can pu,Can.zero _ _,Can.zero _ _,pd.can one_pos⟩,?_,?_⟩
    · simpa [interp] using dθ
    · unfold interp; ring
  · refine ⟨0,0,-(1-ρ+(1-θ)*u),ρ+θ*u,
      ⟨Can.zero _ _,Can.zero _ _,mc.can (neg_neg_of_pos pu),pd.can pv⟩,?_,?_⟩
    · unfold interp; linarith only [p.mid]
    · unfold interp; ring
  · refine ⟨u,-1,0,0,⟨ca,mb.can (by norm_num),Can.zero _ _,Can.zero _ _⟩,?_,?_⟩
    · simp [interp]
    · unfold interp; ring
  · refine ⟨0,-(ρ+θ*u),-u,0,
      ⟨Can.zero _ _,mb.can (neg_neg_of_pos pv),cc,Can.zero _ _⟩,?_,?_⟩
    · unfold interp; linarith only [pρ]
    · unfold interp; ring

private theorem small {G H : ℝ} (g : 0 < G) (h : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ * G < H := by
  obtain ⟨δ,pδ,lt⟩ := exists_between (div_pos h g)
  exact ⟨δ,pδ,(lt_div_iff₀ g).mp lt⟩

theorem Available₁.choose (p : Setup θ ρ a b c d) (h : Available₁ g A B C D) :
    ∃ α β γ ν, Moves g A B C D α β γ ν ∧ First θ ρ a b c d α β γ ν := by
  obtain ⟨δ,pδ,lt⟩ := small (sub_pos.mpr p.above) (sub_pos.mpr p.below)
  have pu := add_pos (sub_pos.mpr p.right)
    (mul_pos (sub_pos.mpr (p.mid.trans p.right)) pδ)
  have q : (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨
      (Minus g B ∧ (Can g A δ ∨ Can g C (-δ))) := by
    rcases h with ⟨pd|mb,ac⟩
    · exact Or.inl ⟨pd,ac⟩
    · exact Or.inr ⟨mb,ac.imp (fun pa => pa.can pδ)
        (fun mc => mc.can (neg_neg_of_pos pδ))⟩
  obtain ⟨α,β,γ,ν,m,lo,eq⟩ := solve p pu q
  have pr := sub_pos.mpr lo
  refine ⟨α,β,γ,ν,m,lo,sub_pos.mp (eq.symm ▸ mul_pos pδ pr),?_⟩
  rw [eq,mul_comm δ,mul_assoc]
  exact mul_lt_mul_of_pos_left lt pr

theorem Available₂.choose (p : Setup θ ρ a b c d) (h : Available₂ g A B C D) :
    ∃ α β γ ν, Moves g A B C D α β γ ν ∧ Second θ ρ α β γ ν := by
  obtain ⟨δ,pδ,lt⟩ := small (sub_pos.mpr (p.mid.trans p.right)) (sub_pos.mpr p.right)
  have pu : 0 < 1-ρ+(1-θ)*(-δ) := by linarith only [lt]
  have q : (Plus g D ∧ (Plus g A ∨ Minus g C)) ∨
      (Minus g B ∧ (Can g A (-δ) ∨ Can g C (- -δ))) := by
    rcases h with l|⟨mb,ac⟩
    · exact Or.inl l
    · exact Or.inr ⟨mb,ac.imp (fun ma => ma.can (neg_neg_of_pos pδ))
        (fun pc => pc.can (by simpa using pδ))⟩
  obtain ⟨α,β,γ,ν,m,lo,eq⟩ := solve p pu q
  have pr := sub_pos.mpr lo
  have rev : interp ρ γ ν - α = δ * (interp θ γ ν - β) := by linarith only [eq]
  refine ⟨α,β,γ,ν,m,lo,sub_pos.mp (rev.symm ▸ mul_pos pδ pr),?_⟩
  rw [rev,← mul_assoc,mul_comm _ δ]
  exact mul_lt_mul_of_pos_right lt pr

end
end Tame.Placed

end
