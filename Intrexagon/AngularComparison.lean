module

public import Intrexagon.AngularSecant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {F W : Set ℝ}
  {C : Set Pt}
open Graph
namespace Axis
variable {F : Axis} {σ : ℝ}
open Level

theorem Shows.on_side (h : F.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (u : OnCone J K t C i) (σ : ℝ) :
    F.PlacedOn J K t p i σ := by
  filter_upwards [(GraphAt.on_cone h m).mp u] with y s
  rw [s,sub_self,mul_zero]

theorem Shows.comparison (h : F.Shows C (proj J K t p))
    (a : proj J K t p ∈ C) (c : F.Curved (proj J K t p))
    (n : depth J K t p < 0) (si : SameAngle J K t p i) (sj : SameAngle J K t p j)
    (b : Bond J K p i j)
    (sign : 0 < factor J K t p j ∨ factor J K t p i < 0)
    (l : F.PlacedOn J K t p i 1) (r : F.PlacedOn J K t p j (-1)) :
    ¬ OrdinaryFull J K p i j := by
  let W := look J F.a F.b
  let f := fun x => F.σ*F.g x
  obtain ⟨m,hm⟩ := GraphAt.lip h
  let M := ‖F.σ‖₊ * m
  have lip : LipschitzWith M f := (lipschitzWith_smul F.σ).comp hm
  have curve : StrictNear f (proj W K t p).1 := by dsimp [W]; rw [proj_look]; exact c
  obtain ⟨u,v,q,g⟩ := curve.convex
  have center : F.g (proj W K t p).1 = (proj W K t p).2 := by
    dsimp [W]; rw [proj_look]; exact (GraphAt.graph h).self_of_nhdsWithin a
  have near {i : ℝ} (m : SameAngle J K t p i) (d : front J K p i) :
      ∀ᶠ x in 𝓝 i, depth W K t x ≠ 0 ∧ front W K p x ∧ (proj W K t x).1 ∈ Ioo u v := by
    have k := (same_look F.a F.nz).mpr m
    have ct : Tendsto (proj W K t) (𝓝 i) (𝓝 (proj W K t p)) := k.2 ▸ angle_ct k.1
    exact ((depth_ct W K t).continuousAt.eventually_ne k.1).and
      (((show front W K p i from d).near tendsto_const_nhds tendsto_id).1.and
      (ct.fst_nhds.eventually (isOpen_Ioo.mem_nhds q)))
  have pi : Tendsto Prod.fst (𝓝 (i,j)) (𝓝 i) := continuous_fst.tendsto _
  have pj : Tendsto Prod.snd (𝓝 (i,j)) (𝓝 j) := continuous_snd.tendsto _
  have fi := factor_cont tendsto_const_nhds pi b.low t
  have fj := factor_cont tendsto_const_nhds pj b.high t
  have ps : ∀ᶠ w : ℝ × ℝ in 𝓝 (i,j),
      0 < factor W K t p w.2 ∨ factor W K t p w.1 < 0 :=
    sign.elim (fun u => (fj.eventually (lt_mem_nhds u)).mono fun _ a => Or.inl a)
      (fun u => (fi.eventually (gt_mem_nhds u)).mono fun _ a => Or.inr a)
  apply no_full (m:=(M:ℝ)) F.nz F.sign
  filter_upwards [pi.eventually (near si b.low),pj.eventually (near sj b.high),
    pi.eventually l,pj.eventually r,ps,fj.eventually_lt fi (factor_lt n b.low b.high b.lt)]
    with w ⟨xi,yi,x⟩ ⟨xj,yj,y⟩ ll rr s lt
  have k := secant lip g q x y s (show factor W K t p w.2 < factor W K t p w.1 from lt)
  change 1*F.σ*factor W K t p w.1*((proj W K t w.1).2 - F.g (proj W K t w.1).1) ≤ 0 at ll
  change -1*F.σ*factor W K t p w.2*((proj W K t w.2).2 - F.g (proj W K t w.2).1) ≤ 0 at rr
  dsimp only [f] at k
  rw [center] at k
  rw [read (show depth W K t p ≠ 0 from n.ne) xi yi,read (show depth W K t p ≠ 0 from n.ne) xj yj]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul,add_sub_add_left_eq_sub]
  linarith only [ll,rr,k]

end Axis
end
end Tame.Angle

end
