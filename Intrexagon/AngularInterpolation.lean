module

public import Intrexagon.AngularTraverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v w r s : ℝ} {D F V W : Set ℝ}
  {A B T : Pt} {U : Set Pt}

variable {σ M : ℝ} {g : ℝ → ℝ}

def ConvexNear (g : ℝ → ℝ) (x : ℝ) :=
  ∃ l r, x ∈ Ioo l r ∧ ConvexOn ℝ (Ioo l r) g

open AffineMap

theorem Lens.convex (l : Lens J K t p D g) (h : LimitTest J K t p i j D σ)
    (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (fi : front J K p i) (fj : front J K p j) (ne : factor J K t p i ≠ factor J K t p j)
    (on : ∀ᶠ u in 𝓝 i, g (proj J K t u).1 = (proj J K t u).2) :
    ConvexNear (fun x => (reciprocal J K t p j - reciprocal J K t p i)*(σ*g x))
      (proj J K t p).1 := by
  let r := factor J K t p j / factor J K t p i
  let M := |r| + 1
  obtain ⟨V,mv,U,mu,W,mw,good⟩ := ranges fi fj si.1 sj.1 ne
  obtain ⟨m,_,S,ms,T,mt,e⟩ := h
  have v := l.viewers _ (inter_mem (mem_nhdsWithin_of_mem_nhds mv) e)
  have y := l.mates j (Or.inr sj) _ (inter_mem mw mt)
  obtain ⟨a,b,mi,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (inter_mem mu ms)
    (inter_mem on ((depth_ct J K t).continuousAt.eventually_ne si.1)))
  have z := l.mates i (Or.inr si) _ (isOpen_Ioo.mem_nhds mi)
  let f := fun u => (proj J K t u).1
  have c : ContinuousOn f (Ioo a b) :=
    fun _ m => (angle_ct (k m).2.2).fst.continuousWithinAt
  have cover : f '' (Ioo a b) ∈ 𝓝 (proj J K t p).1 := by
    filter_upwards [z] with x ⟨u,eu,_,d⟩ using ⟨u,eu,congrArg Prod.fst d⟩
  have pair := horizontal_intermediate isPreconnected_Ioo c cover M
  rw [nhds_prod_eq] at pair
  obtain ⟨H,hH,joint⟩ := eventually_prod_self_iff'.mp pair
  obtain ⟨L,R,mem,take⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hH (inter_mem v y))
  refine ⟨L,R,mem,Tested.convex (r := r) (M := M) ?_
    ((l.cont.const_mul σ).const_mul _) (convex_Ioo _ _)⟩
  intro x hx y hy
  have cross := joint x (take hx).1 y (take hy).1
  obtain ⟨q,⟨mq,hq,tests⟩,_,eq⟩ := (take hx).2.1
  obtain ⟨v,⟨mv,vt⟩,nv,ev⟩ := (take hy).2.2
  let F := fun u => factor J K t q v / factor J K t q u
  have ft (u) (a' : u ∈ Ioo a b) := tests u (k a').1.2 v vt
  have g' (u) (a' : u ∈ Ioo a b) := good q mq u (k a').1.1 v mv
  have cf : ContinuousOn F (Ioo a b) :=
    fun u m => (show ContinuousAt F u from tendsto_const_nhds.div (factor_cont tendsto_const_nhds tendsto_id
      (ft u m).1 t) (g' u m).1).continuousWithinAt
  obtain ⟨u,m',hu⟩ := cross F cf (fun u z => (g' u z).2.1.bound)
  obtain ⟨fu,fv,d⟩ := ft u m'
  have e' : proj J K t u = (f u,g (f u)) := Prod.ext rfl (k m').2.1.symm
  have k' := matched_test hq fu fv (k m').2.2 nv eq e' ev hu d
  refine ⟨F u,(g' u m').2.1,?_⟩
  rw [show lineMap x y (F u) = f u by rw [lineMap_apply_ring',add_comm,← hu]]
  exact (g' u m').compare k'

end
end Tame.Angle

end
