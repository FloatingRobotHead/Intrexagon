module

public import Intrexagon.SlopeDisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Poly
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {F : Domain → R3} {x y : R3} {u v z : Plane} {t : T} {a b r : ℝ}
open Tame.Cut Banks
variable {m : ℤ} {d e h : Plane → R3} {k l : ℝ} {p q : R3}
open Square

def sweep (r : ℝ) (z : Plane) : R3 := (r * (2*‖z‖-1),annDir z)

theorem sweep_pl (r) : Form Hole.band (sweep r) := by
  have q := Writes.ident Hole.band id
  exact (((q.norm2.mul 2).sub (Writes.const _ _ 1)).mul r).prod (dir_form q)

theorem sweep_edge (r) (i : z ∈ Poly.edge) : sweep r z = (r,z) := by
  simp only [sweep,annDir_one (edge_iff.mp i),edge_iff.mp i]
  congr 1
  ring

theorem sweep_half (r) (h : ‖z‖ = 1/2) :
    sweep r z = (0,(2:ℝ) • z) := by
  rw [sweep,annDir_half h,h]
  congr 1
  ring

theorem sweep_fit (i : 0 < r) : Fit (sweep r) Hole.band (band 0 r) := by
  have c : Continuous (sweep r) :=
    (continuous_const.mul ((continuous_const.mul continuous_norm).sub continuous_const)).prodMk annDir_cont
  refine ⟨c.continuousOn,?_,?_,?_⟩
  · intro x m
    exact ⟨⟨mul_nonneg i.le (by linarith [m.1]),
      mul_le_of_le_one_right i.le (by linarith [m.2])⟩,Hole.dir_edge m⟩
  · intro x a y b e
    have h : r*(2*‖x‖-1) = r*(2*‖y‖-1) := congrArg Prod.fst e
    have n : ‖x‖ = ‖y‖ := by linarith [mul_left_cancel₀ i.ne' h]
    exact annDir_inj n (congrArg (Prod.snd : R3 → Plane) e)
  rintro ⟨t,y⟩ ⟨⟨a,b⟩,m⟩
  let k := (t/r+1)/2
  have j : 1/2 ≤ k := by unfold k; linarith [div_nonneg a i.le]
  have l : k ≤ 1 := by unfold k; linarith [(div_le_one i).mpr b]
  obtain ⟨v,w⟩ := radial_spec j l m
  exact ⟨_,⟨j.trans_eq v.symm,v.trans_le l⟩,
    Prod.ext (show r*(2*‖radial k y‖-1) = t by
      rw [v]; dsimp [k]; field_simp; ring) w⟩

theorem double_fit : Fit (fun x : Plane => (2:ℝ) • x) Hole.core slab := by
  refine ⟨(continuous_const_smul _).continuousOn,(fun _ m => Hole.core_double m),
    (fun _ _ _ _ e => (smul_right_inj (by norm_num : (2:ℝ) ≠ 0)).mp e),?_⟩
  exact fun x m => ⟨half x,half_in m,double_half x⟩

theorem Lining.band_fit (t : Lining F) (n : b < a+1) :
    Fit (twistMap F m) (band a b) (wallBand F m a b) :=
  Fit.inclusion t.twist_cont (t.twist_inj n)

theorem ProperDisk.attach (p : ProperDisk F m 0 d) (t : Lining F)
    (i : 0 < r) (l : r < 1) :
    ∃ e, Disk e ∧ panel e = panel d ∪ wallBand F m 0 r ∧
      (∀ z ∈ Poly.edge, e z = twistMap F m (r,z)) := by
  have a : Fit (d ∘ fun x : Plane => (2:ℝ) • x) Hole.core (panel d) :=
    (Fit.inclusion p.cont p.inj).comp double_fit
  have b := (t.band_fit (m:=m) (a:=0) (by simpa using l)).comp (sweep_fit i)
  have v : EqOn (d ∘ fun x : Plane => (2:ℝ) • x) (twistMap F m ∘ sweep r) (Hole.core ∩ Hole.band) := by
    intro x n
    have h := le_antisymm n.1 n.2.1
    rw [comp_apply,comp_apply,sweep_half _ h,p.rim_eq _ (by rw [← annDir_half h]; exact Hole.dir_edge n.2)]
  have j : panel d ∩ wallBand F m 0 r ⊆
      (d ∘ fun x : Plane => (2:ℝ) • x) '' (Hole.core ∩ Hole.band) := by
    intro y n
    obtain ⟨z,g,rfl⟩ := p.touch.subset ⟨n.1,image_mono skin_tube (wallBand_skin n.2)⟩
    have h : ‖half z‖ = 1/2 := by rw [half_norm,edge_iff.mp g]
    exact ⟨half z,⟨h.le,h.ge,by rw [h]; norm_num⟩,by rw [comp_apply,double_half,p.rim_eq _ g]⟩
  obtain ⟨e,k,u,w⟩ := a.glue b (isClosed_le continuous_norm continuous_const)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) v j
  rw [← Hole.core_cover] at k
  refine ⟨e,⟨k.cont,k.inj,?_⟩,k.image,?_⟩
  · rw [Hole.core_cover]
    exact (p.pl.comp ((Writes.ident _ id).smul (2:ℝ)) double_fit.maps).congr u.symm |>.join
      ((t.twist_form.comp (sweep_pl r) (sweep_fit i).maps).congr w.symm)
  intro z m
  rw [w (show z ∈ Hole.band by rw [Hole.band,mem_ofPred_eq,edge_iff.mp m]; norm_num),
    comp_apply,sweep_edge _ m]

end
end Tame.Subdivision

end
