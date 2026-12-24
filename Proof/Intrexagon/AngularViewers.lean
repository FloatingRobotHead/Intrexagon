module

public import Intrexagon.AngularCoverage
public import Intrexagon.WeakVision

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i k x y z u v w r s L : ℝ} {I D F V : Set ℝ}
  {A : Pt} {C H : Set Pt}
open Graph

structure Viewing (J : Camera) (K : Knot) (t : ℝ) (D : Set ℝ) (C : Set Pt) : Prop where
  faithful : Faithful J
  live : D ⊆ Ioo t (t+1)
  neg : ∀ p ∈ D, depth J K t p < 0
  nonempty : C.Nonempty
  compact : IsCompact C
  rich : Rich J C
  cover : MinimalCover (proj J K t) D C

theorem first_viewers (w : View.Window K t I) (h : Bent K t I) :
    ∃ (J : Camera) (C : Set Pt) (D : Set ℝ), D ⊆ I ∧ Viewing J K t D C := by
  obtain ⟨J,C,D,f,e,k,r,s,n,c⟩ := rich_angles w h
  exact ⟨J,C,D,s,f,s.trans w.sub,n,e,k,r,c⟩

variable {F₀ : View.Form} {Q : Set D}

theorem norm_ray (f : Faithful J) (n : depth J K t i ≠ 0) {v : Space} (d : J.L v = 1)
    (e : proj J K t i = (J.X v,J.Y v)) : alt J K t i • ray K t i = v := by
  apply sub_eq_zero.mp
  apply f
  · rw [map_sub,map_smul,smul_eq_mul,d]
    exact sub_eq_zero.mpr (inv_mul_cancel₀ n)
  · rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (congrArg Prod.fst e)
  · rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (congrArg Prod.snd e)

theorem Viewing.determines (v : Viewing J K t D C) (o : IsOpen Q) (m : Q.Nonempty)
    (h : ∀ p ∈ Q, F₀ (ray K t p) = 0) : F₀ = 0 := by
  by_contra n
  obtain ⟨V,u,s,e⟩ := v.cover.open_part o m
  obtain ⟨H,b,_,f⟩ := v.rich.part u s
  obtain ⟨x,hx,z,a⟩ := f F₀ n
  obtain ⟨y,g,yx⟩ := b z
  obtain ⟨p,w,rfl⟩ := e g
  have l := norm_ray v.faithful (v.neg p p.property).ne hx
    (show proj J K t p = (J.X x,J.Y x) from yx)
  exact a (by rw [← l,map_smul,h _ w,smul_zero])

theorem Viewing.escapes (v : Viewing J K t D C) :
    EscapesLines (K.curve ∘ (Subtype.val : D → ℝ)) := by
  intro Q o m A n
  obtain ⟨F,u,z,nf⟩ := Level.normal_two (A - K.curve t) n
  by_contra! h
  apply nf
  apply v.determines o m
  intro p w
  obtain ⟨r,e⟩ := Submodule.mem_span_singleton.mp
    (show K.curve p - A ∈ Submodule.span ℝ {n} from h p w)
  have eq : ray K t p = (A - K.curve t) + r • n := by rw [e]; unfold ray; abel
  rw [eq,map_add,map_smul,u,z,smul_zero,add_zero]

end
end Tame.Angle

end
