module

public import Intrexagon.AngularOverlap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s L : ℝ} {F : Set ℝ}
  {A B : Pt} {U : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {X Y : Pt} {σ : ℝ}
open Engulf

theorem no_full {m : ℝ} (n : b ≠ 0) (s : σ ≠ 0)
    (h : ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j),
      σ*((proj (look J a b) K p w.1).2 - (proj (look J a b) K p w.2).2) ≤
       m * |(proj (look J a b) K p w.1).1 - (proj (look J a b) K p w.2).1|) :
    ¬ OrdinaryFull J K p i j := by
  intro full
  obtain ⟨u,v,e,G,l,r,_,k,y⟩ := full (σ • (a,b))
  have z := ((cont_shear a b).continuousAt.tendsto.comp k)
  rw [up a n] at z
  have q : σ*σ ≤ m*|(0:ℝ)| := by
    apply le_of_tendsto_of_tendsto (z.snd_nhds.const_mul σ) (z.fst_nhds.abs.const_mul m)
    filter_upwards [(l.prodMk_nhds r).eventually h,y] with i d t
    simp only [proj_look,t.2,translate,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,add_sub_cancel_left,abs_mul,abs_of_pos t.1] at d
    apply le_of_mul_le_mul_left _ t.1
    simp only [Function.comp_apply]
    linarith only [d]
  rw [abs_zero,mul_zero] at q
  exact (mul_self_pos.mpr s).not_ge q

theorem downward {A B : Set Pt} {m : ℝ} {g : ℝ → ℝ}
    (n : F.σ = 1)
    (h : Tight (shear F.a F.b '' A) (shear F.a F.b '' B) m g) (x : X ∈ A) (y : X ∈ B) :
    ∃ U, Side U X ∧ F.Descends U ∧ A ⊆ closure U ∧ Disjoint B U ∧ B ∩ closure U ⊆ A := by
  let J := Clear.frame F.a F.b F.nz
  let L := J.trans (Clear.flatten g (h.bound.cont h.pos))
  let U := L ⁻¹' below
  have o (Y : Pt) : Y ∈ U ↔ (shear F.a F.b Y).2 < g (shear F.a F.b Y).1 := by
    change (shear F.a F.b Y).2 - g (shear F.a F.b Y).1 < 0 ↔ _
    exact sub_neg
  have c (Y : Pt) : Y ∈ closure U ↔ (shear F.a F.b Y).2 ≤ g (shear F.a F.b Y).1 := by
    rw [show U = L ⁻¹' below from rfl,← L.preimage_closure,closure_below]
    change (¬ 0 < (shear F.a F.b Y).2 - g (shear F.a F.b Y).1) ↔ _
    rw [not_lt,sub_nonpos]
  have k : A ⊆ closure U := fun Y m => (c _).mpr (h.lower _ (mem_image_of_mem _ m))
  have z : (L X).2 = 0 := sub_eq_zero.mpr (le_antisymm ((c _).mp (k x))
    (h.upper _ (mem_image_of_mem _ y)))
  refine ⟨U,(down_side z).pull,?_,k,?_,?_⟩
  · intro Y m d p
    rw [o,sub_eq_add_neg,← neg_smul,translate,axis,up _ F.nz,n]
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      mul_zero,add_zero,mul_one]
    linarith only [(c _).mp m,p]
  · exact disjoint_left.mpr fun Y m e =>
      ((o _).mp e).not_ge (h.upper _ (mem_image_of_mem _ m))
  intro Y u
  have e := le_antisymm (h.upper _ (mem_image_of_mem _ u.1)) ((c _).mp u.2)
  exact (undo F.a F.nz).injective.mem_set_image.mp
    ((h.equal _ e).mpr (mem_image_of_mem _ u.1))

end Axis
end
end Tame.Angle

end
