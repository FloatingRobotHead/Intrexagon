module

public import Intrexagon.AngularDirection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {p t a b c d k x v r s : ℝ} {F : Set ℝ} {A B : Pt} {C : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X : Pt} {σ : ℝ}

def Curved (F : Axis) (A : Pt) :=
  StrictNear (fun x => F.σ*F.g x) (shear F.a F.b A).1

open AffineMap

theorem gap_pos (F : Axis) (X : Pt)
    (h : 0 < F.σ*((shear F.a F.b X).2 - F.g (shear F.a F.b X).1)) : 0 < F.gap X := by
  apply pos_of_mul_pos_left _ (sq_nonneg F.σ)
  rw [gap,pow_two,← mul_assoc,div_mul_cancel₀ _ F.sign,mul_comm]
  exact h

theorem Shows.mid_pos (h : F.Shows C A) (c : F.Curved A) (m : A ∈ C) :
    ∀ᶠ B in 𝓝[C] A, A ≠ B → 0 < F.gap (lineMap A B (1/2:ℝ)) := by
  obtain ⟨l,r,a,v⟩ := c
  have t := (cont_shear F.a F.b).continuousAt.fst.eventually (isOpen_Ioo.mem_nhds a)
  filter_upwards [GraphAt.graph h,t.filter_mono nhdsWithin_le_nhds] with B e b ne
  have d : F.g (shear F.a F.b A).1 = (shear F.a F.b A).2 :=
    mem_of_mem_nhdsWithin m (GraphAt.graph h)
  have n : (shear F.a F.b A).1 ≠ (shear F.a F.b B).1 := fun q =>
    ne ((undo _ F.nz).injective (Prod.ext q (d.symm.trans ((congrArg F.g q).trans e))))
  have p : 0 < (1/2:ℝ) := half_pos zero_lt_one
  have s := v.2 a b n p p (add_halves _)
  apply gap_pos
  have w : shear F.a F.b (lineMap A B (1/2:ℝ)) =
      lineMap (shear F.a F.b A) (shear F.a F.b B) (1/2:ℝ) := by
    rw [shear_eq,lineMap_apply_module,map_add,map_smul,map_smul,lineMap_apply_module]
  rw [w,mul_sub,sub_pos,lineMap_apply_module,sub_half]
  simp only [smul_eq_mul,d,e] at s
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_add,
    mul_left_comm F.σ (1/2)]
  exact s

theorem Shows.near (h : F.Shows C A) :
    ∃ᶠ B in 𝓝[C] A, A ≠ B := by
  apply h.along.frequently
  exact ((frequently_gt_nhds (F.col A))).mono fun x k e =>
    k.ne ((congrArg F.col e).trans (F.on_line _))

theorem Shows.curved (h : F.Shows C A) (k : G.Shows C A) (m : A ∈ C)
    (f : F.Curved A) (g : G.Curved A) : F.Agrees G C A := by
  apply h.agree k
  have t : Tendsto (fun B => lineMap A B (1/2:ℝ)) (𝓝[C] A) (𝓝 A) := by
    have ct : Continuous (fun B => lineMap A B (1/2:ℝ)) := by
      simp only [lineMap_apply_module]; fun_prop
    simpa using (ct.tendsto A).mono_left (nhdsWithin_le_nhds (s := C))
  apply t.frequently
  exact (h.near.and_eventually ((h.mid_pos f m).and (k.mid_pos g m))).mono
    fun _ ⟨n,p,q⟩ => mul_pos (p n) (q n)

end Axis
end
end Tame.Angle

end
