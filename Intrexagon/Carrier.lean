module

public import Intrexagon.PushExterior
public import PhaseEdges

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set Function Topology Filter Metric WeakSakuma WeakSakuma.Radial Ray.Box
open scoped OnePoint
noncomputable section
variable {E : Type} [TopologicalSpace E] [T2Space E]
  {K : Knot} {F : Domain → E} {e : OnePoint Space ≃ₜ E} {ρ : ℝ}

structure Carrier (K : Knot) (e : OnePoint Space ≃ₜ E) (F : Domain → E) where
  continuous : Continuous F
  injective : InjOn F DoubleTube
  interior : IsOpen (F '' OpenDouble)
  a : ℝ → ℝ
  b : ℝ → Turn.Z
  ca : Continuous a
  cb : Continuous b
  shift : ∀ x (n : ℤ), a (x+n) = a x + n
  seam : b 1 = b 0
  bound : ∀ x, ‖b x‖ < 1
  reads : ∀ x, F (modOne (a x),b x) = e (K.curve x)

namespace Carrier
variable (C : Carrier K e F)
include C

theorem radius :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/10 ∧ MapsTo (e ∘ OnePoint.some) (Ray.Tube K ρ) (F '' Tube) := by
  have sub : range K.curve ⊆ (e ∘ OnePoint.some) ⁻¹' (F '' OpenTube) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,C.bound t,C.reads t⟩
  obtain ⟨r,hr,near⟩ := (Ray.knot_compact K).exists_thickening_subset_open
    ((unit_open F C.continuous C.injective C.interior).preimage (e.continuous.comp OnePoint.continuous_coe)) sub
  let ρ := min (r/2) (1/20)
  refine ⟨ρ,lt_min (by positivity) (by norm_num),lt_of_le_of_lt (min_le_right _ _)
    (by norm_num),?_⟩
  rintro x ⟨y,hy,d⟩
  have bound : ρ ≤ r/2 := min_le_left _ _
  obtain ⟨p,hp,eq⟩ := near (mem_thickening_iff.mpr ⟨y,hy,show dist x y < r by linarith⟩)
  exact ⟨p,(show ‖p.2‖ < 1 from hp).le,eq⟩

section

theorem exterior_of_escape (near : MapsTo (e ∘ OnePoint.some) (Ray.Tube K ρ) (F '' Tube))
    {n : ℤ} (esc : RayEscape K ρ n) : ExteriorWinding F n := by
  obtain ⟨J,cJ,mJ,left,back⟩ := Turn.decode C.continuous (unit_inj F C.injective)
  obtain ⟨u,A,B,cu,eu,cA,cB,sA,sB,inside,away,start,join,finish⟩ := esc
  let E0 := e ∘ (OnePoint.some : Space → OnePoint Space)
  have ec : Continuous E0 := e.continuous.comp OnePoint.continuous_coe
  let L (p : I × I) := J (E0 (A (p.2,p.1)))
  have cl : Continuous L :=
    cJ.comp_continuous (ec.comp (cA.comp continuous_swap))
      (fun p => near (inside _))
  have sl (s : I) : L (s,1) = L (s,0) := by simp only [L,sA]
  obtain ⟨w,cw,lw,ew⟩ := PhaseEdges.circle_lift_transport (fun p => (L p).1) cl.fst
    (fun s => congrArg Prod.fst (sl s)) (a := C.a ∘ u) (n := n) (C.ca.comp cu)
    (fun t => by
      change modOne (C.a (u t)) = (J (E0 (A (t,0)))).1
      unfold E0
      rw [comp_apply,start,← C.reads,left _ (C.bound (u t)).le])
    (by simp only [comp_apply,eu,C.shift])
  let Y : I × I → E := e ∘ B
  have cY : Continuous Y := e.continuous.comp cB
  let path (t : I) : Turn.Strip := (C.a t,C.b t)
  have cp : Continuous path := (C.ca.comp continuous_subtype_val).prodMk
    (C.cb.comp continuous_subtype_val)
  have one : (path 1).1 = (path 0).1 + 1 := by
    simpa [path] using C.shift 0 1
  have clear (t : I) : F (Turn.wrap (path t)) ∉ range Y := by
    rintro ⟨p,hp⟩
    change e (B p) = F (modOne (C.a t),C.b t) at hp
    rw [C.reads] at hp
    exact away p ⟨K.curve t,mem_range_self _,(e.injective hp).symm⟩
  obtain ⟨R,g,cR,rout,_,cg,act⟩ := Turn.push C.continuous (unit_inj F C.injective)
    (unit_open F C.continuous C.injective C.interior) (isCompact_range cY).isClosed
    cp one C.seam (fun t => C.bound t) clear
  let P (x : I) := L (1,x)
  have cP : Continuous P := cl.comp (continuous_const.prodMk continuous_id)
  have link (x : I) : F (P x) = Y (x,0) := by
    change F (P x) = e (B (x,0))
    rw [join]
    exact back _ (near (inside (x,1)))
  have hp (x : I) : P x ∈ Tube ∩ F ⁻¹' range Y :=
    ⟨mJ _,(show F (P x) ∈ range Y from ⟨(x,0),(link x).symm⟩)⟩
  let V (x : I) := ((P x).1,g (P x))
  have cv : Continuous V := cP.fst.prodMk (cg.comp_continuous cP hp)
  have ok (x : I) := act (P x) (hp x).1 (hp x).2
  have cH : Continuous (R ∘ Y) := cR.comp_continuous cY (fun _ => mem_range_self _)
  let H (p : I × I) : ↥((core F)ᶜ) :=
    ⟨R (Y (p.2,p.1)),exterior_subset F (rout _ (mem_range_self _))⟩
  have hcont : Continuous H := (cH.comp continuous_swap).subtype_mk _
  refine ⟨V,w,cv,?_,?_,cw,lw,ew,fun x => H (0,x),?_,H,hcont,fun _ => rfl,?_,?_⟩
  · exact congrArg (fun z : Domain => (z.1,g z)) (sl 1)
  · intro x
    change 0 < ‖g (P x)‖ ∧ ‖g (P x)‖ ≤ 1
    rw [(ok x).1]
    exact ⟨zero_lt_one,le_rfl⟩
  · intro x
    change R (Y (x,0)) = F (V x)
    rw [← link,(ok x).2]
  · intro t
    apply Subtype.ext
    simp only [H,Y,comp_apply,finish]
  · intro t
    apply Subtype.ext
    simp only [H,Y,comp_apply,sB]

theorem total_of_escapes (near : MapsTo (e ∘ OnePoint.some) (Ray.Tube K ρ) (F '' Tube))
    (total : Winding.Total (RayEscape K ρ) 1) : TotalOne F := by
  obtain ⟨ns,w,one⟩ := total
  exact ⟨ns,fun n hn => C.exterior_of_escape near (w n hn),one⟩

end
end Carrier
end
end Tame

end
