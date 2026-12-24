module

public import Intrexagon.AngularPersistent
public import Intrexagon.TightGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z u v r s : ℝ} {D V : Set ℝ} {A B : Pt}
  {C H U : Set Pt}
open Graph
open scoped NNReal

structure Coverage (J : Camera) (K : Knot) (t p : ℝ) (D : Set ℝ) (C : Set Pt) : Prop where
  compact : IsCompact C
  mem : proj J K t p ∈ C
  neg : depth J K t p < 0
  see : ∀ V ∈ 𝓝[D] p, proj J K t '' V ∈ 𝓝[C] (proj J K t p)
  hit : ∀ i, SameAngle J K t p i → ∀ V ∈ 𝓝 i, proj J K t '' V ∈ 𝓝[C] (proj J K t p)
  approach : ∃ᶠ i in 𝓝 t, SameAngle J K t p i

def Wide (C : Set Pt) (A : Pt) (a b : ℝ) : Prop :=
  ∀ U ∈ 𝓝[C] A, (fun B => (shear a b B).1) '' U ∈ 𝓝 (shear a b A).1

def Over (J : Camera) (K : Knot) (t : ℝ) (V : Set ℝ) (A : Pt) : Prop :=
  ∃ i ∈ V, depth J K t i ≠ 0 ∧ proj J K t i = A

theorem Coverage.others (h : Coverage J K t p D C) (m : SameAngle J K t p i)
    (v : V ∈ 𝓝 i) : ∀ᶠ A in 𝓝[C] (proj J K t p), Over J K t V A := by
  have e := (depth_ct J K t).continuousAt.eventually_ne m.1
  filter_upwards [h.hit i m _ (inter_mem v e)] with A ⟨x,⟨u,d⟩,f⟩ using ⟨x,u,d,f⟩

theorem Coverage.angles (h : Coverage J K t p D C) (m : i = t ∨ SameAngle J K t p i)
    (v : V ∈ 𝓝 i) : ∀ᶠ A in 𝓝[C] (proj J K t p), Over J K t V A := by
  rcases m with rfl|u
  · obtain ⟨x,g,z⟩ := (h.approach.and_eventually (eventually_eventually_nhds.mpr v)).exists
    exact h.others g z
  exact h.others u v

theorem exchange_bound (n : depth J K t p < 0) (l : front J K p i)
    (r : front J K p j) (d : alt J K p i < alt J K p j)
    (s : ConeBound J K p x i j) (ni : depth J K t i ≠ 0) (nj : depth J K t j ≠ 0)
    (view : proj J K t p = A) (u : proj J K t i = B) (v : proj J K t j = B) :
    B.2 - A.2 ≤ x * |B.1 - A.1| := by
  have pos := sub_pos.mpr (factor_lt n l r d)
  have eq : proj J K p i - proj J K p j =
      (factor J K t p i - factor J K t p j) • (B-A) := by
    rw [read n.ne ni l,read n.ne nj r,view,u,v,sub_smul]
    abel
  change (proj J K p i - proj J K p j).2 ≤ x * |(proj J K p i - proj J K p j).1| at s
  rw [eq,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_eq_mul,abs_mul,abs_of_pos pos,
    mul_left_comm] at s
  exact le_of_mul_le_mul_left s pos

variable {m : ℝ} {S R' : Set ℝ}

theorem Persistent.exchange (h : Persistent (look J a b) K t p i j D m S R')
    (c : Coverage J K t p D C) (l : i = t ∨ SameAngle J K t p i)
    (r : j = t ∨ SameAngle J K t p j) :
    ∃ H ∈ 𝓝[C] (proj J K t p), H ⊆ C ∧ IsCompact H ∧
      Engulf.Cone (shear a b '' H) (shear a b '' H) m := by
  have meet := inter_mem (c.angles l h.left) (inter_mem (c.angles r h.right) (c.see _ h.keep))
  obtain ⟨ε,pe,sub⟩ := Metric.mem_nhdsWithin_iff.mp meet
  let H := C ∩ Metric.closedBall (proj J K t p) (ε / 2)
  have parts {A} (a : A ∈ H) := sub
    (show A ∈ Metric.ball (proj J K t p) ε ∩ C from
      ⟨Metric.mem_ball.mpr ((Metric.mem_closedBall.mp a.2).trans_lt (half_lt_self pe)),a.1⟩)
  refine ⟨H,inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds _ (half_pos pe)),
    inter_subset_left,c.compact.inter_right Metric.isClosed_closedBall,?_⟩
  rintro _ ⟨B,v,rfl⟩ _ ⟨A,u,rfl⟩
  obtain ⟨⟨x,mx,nx,ex⟩,⟨y,my,ny,ey⟩,_⟩ := parts v
  obtain ⟨q,⟨n,k⟩,e⟩ := (parts u).2.2
  obtain ⟨f,g,d,s⟩ := k x mx y my
  exact exchange_bound n f g d s nx ny (by rw [proj_look,e]) (by rw [proj_look,ex])
    (by rw [proj_look,ey])

end
end Tame.Angle

end
