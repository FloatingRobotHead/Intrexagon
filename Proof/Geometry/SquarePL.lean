module

public import WeakSakuma
public import Intrexagon.PolyRules

@[expose] public section
namespace WeakSakuma

def FiniteAffine (S : Set (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (c a b : ι → ℝ),
    ∀ x ∈ S, ∃ i, f x = c i + a i * x.1 + b i * x.2

end WeakSakuma

namespace Tame.Poly
open Set WeakSakuma

theorem plane_formula {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : (ℝ × ℝ) →ᵃ[ℝ] E) (x : ℝ × ℝ) :
    a x = a 0 + x.1 • a.linear (1,0) + x.2 • a.linear (0,1) := by
  have h : x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) = x := by ext <;> simp
  rw [show a x = a.linear x + a 0 from congrFun a.decomp x,
    add_assoc (a 0),← map_smul,← map_smul,← map_add,h,add_comm]

theorem finite_iff {S : Set (ℝ × ℝ)} {f : (ℝ × ℝ) → ℝ} :
    FiniteAffine S f ↔ Form S f := by
  constructor
  · rintro ⟨J,fin,c,a,b,t⟩
    have w := Writes.ident S id
    exact Writes.select (fun j x => c j + a j * x.1 + b j * x.2)
      (fun j => ((Writes.const S id (c j)).add (w.fst.mul (a j))).add (w.snd.mul (b j))) t
  rintro ⟨A,a,t⟩
  have := a.fintype
  refine ⟨A,inferInstance,fun r => r.val 0,fun r => r.val.linear (1,0),
    fun r => r.val.linear (0,1),?_⟩
  intro i m
  obtain ⟨b,j,e⟩ := t i m
  refine ⟨⟨b,j⟩,?_⟩
  change f i = b 0 + b.linear (1,0) * i.1 + b.linear (0,1) * i.2
  rw [e,id_eq,plane_formula b,smul_eq_mul,smul_eq_mul,mul_comm i.1,mul_comm i.2]

end Tame.Poly
end
