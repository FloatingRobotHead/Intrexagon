module

public import Intrexagon.TransGeneric

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Transverse
open Set Function Topology Filter Metric WeakSakuma Poly
noncomputable section

variable {x y v : R3} {S : Set R3} {k : Code} {E : R3 ≃ₜ R3}

theorem put_axis {w : Plane} (n : w ≠ 0) :
    ∃ H : Plane ≃L[ℝ] Plane, H w = (1,0) := by
  let a := LinearEquiv.toSpanNonzeroSingleton ℝ Plane w n
  let b := LinearEquiv.toSpanNonzeroSingleton ℝ Plane (1,0) (by simp)
  obtain ⟨L,h⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  have f := h (a 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at f
  exact ⟨L.toContinuousLinearEquiv,by simpa [a,b] using f.symm⟩

def second : R3 := (0,1,0)

theorem put_second (a : v.1 = 0) (b : v ≠ 0) :
    ∃ H : R3 ≃L[ℝ] R3, H v = second ∧ ∀ x, (H x).1 = x.1 := by
  have h : v.2 ≠ 0 := fun e => b (Prod.ext a e)
  obtain ⟨A,t⟩ := put_axis h
  exact ⟨(ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A,Prod.ext a t,fun _ => rfl⟩

def Axial (S : Set R3) (x v : R3) (G : R3 ≃ₜ R3) : Prop :=
  PL.Both G ∧ G 0 = 0 ∧ (∀ᶠ z in 𝓝 0, z+x ∈ S ↔ (G z).1 = 0) ∧
    ∃ U ∈ 𝓝 0, ∀ z ∈ U, ∀ w ∈ U, ∀ t : ℝ, z-w = t • v → G z - G w = t • second

theorem Fits.axis (p : Fits S x k E) (m : x ∈ S) (h : v ∈ tangent k) (n : v ≠ 0) :
    ∃ G, Axial S x v G := by
  have a : (k.1.linear v).1 = 0 := (h _ p.base).2
  have j := k.1.linear_injective_iff.mpr (p.nice _ p.base)
  have b : k.1.linear v ≠ 0 := fun e => n (j (e.trans (map_zero _).symm))
  obtain ⟨H,c,w⟩ := put_second a b
  let G := (((Homeomorph.subRight x).symm.trans E).trans
    (Homeomorph.subRight (E x))).trans H.toHomeomorph
  have q (z) : G z = H (E (z+x)-E x) := rfl
  have u : Tendsto (fun z => z+x) (𝓝 0) (𝓝 x) := by
    have t : Continuous (fun z => z+x) := continuous_id.add continuous_const
    simpa only [zero_add] using t.tendsto 0
  refine ⟨G,(((shift_pl x).symm.trans p.pl).trans (shift_pl (E x))).trans (PL.linear H),
    by rw [q,zero_add,sub_self,map_zero],?_,?_⟩
  · filter_upwards [u.eventually p.flat] with z e
    rw [q,w,Prod.fst_sub,p.flat.self_of_nhds.mp m,sub_zero,e]
  obtain ⟨V,l,t⟩ := p.along
  refine ⟨_,u l,fun z r y s d e => ?_⟩
  have i : z+x-(y+x) = d • v := by rw [add_sub_add_right_eq_sub,e]
  have f := t _ r _ s (i.symm ▸ (tangent k).smul_mem d h)
  rw [q,q,← map_sub,sub_sub_sub_cancel_right,f,i,map_smul,map_smul,c]

def shear (f : R3 → ℝ) (x : R3) := (x.1,x.2.1 + f (x.1,0,x.2.2),x.2.2)

theorem shear_pieces {f : R3 → ℝ} (p : PL.Pieces f) : PL.Pieces (shear f) := by
  intro D k
  let y (x : R3) := (x.1,(0:ℝ),x.2.2)
  have a := Writes.ident D id
  have w : Form D y := a.fst.prod ((Writes.const D id _).prod a.snd.snd)
  have c : Continuous y := by unfold y; fun_prop
  have t : Form (y '' D) f := p _ (k.image c)
  exact a.fst.prod ((a.snd.fst.add (t.comp w (mapsTo_image y D))).prod a.snd.snd)

theorem shear_map {f : R3 → ℝ} (c : Continuous f) (p : PL.Pieces f) :
    ∃ H : R3 ≃ₜ R3, PL.Both H ∧ ∀ x, H x = shear f x := by
  have t : PL.Pieces (-f) := fun D k => (show Form D f from p _ k).neg
  let H : R3 ≃ₜ R3 :=
    { toFun := shear f
      invFun := shear (-f)
      left_inv := fun x => by simp [shear]
      right_inv := fun x => by simp [shear]
      continuous_toFun := by unfold shear; fun_prop
      continuous_invFun := by unfold shear; fun_prop }
  exact ⟨H,⟨shear_pieces p,shear_pieces t⟩,fun _ => rfl⟩

end
end Tame.Transverse

end
