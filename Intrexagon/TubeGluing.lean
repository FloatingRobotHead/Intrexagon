module

public import Intrexagon.TubeHalves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Subdivision
open Set Function Topology Filter Metric WeakSakuma Banks
open Double (Sphere)
open scoped OnePoint
noncomputable section
variable {K : Knot} {G H J : Space ≃ₜ R3} {S : Set Space} {a b v t l r : ℝ}
  {I O L R P : Set Sphere} {M : Set R3} {d e f : Plane → R3}
open Tame.Cut
open Poly Square
variable {F G₀ : R3 → Sphere} {f : R3 → R3} {x y : R3}
open WeakSakuma.Radial
variable {s : ℝ} {z : Plane} {R : Domain → Sphere}

theorem bottom_mem (m : z ∈ slab) : ((-1,z) : R3) ∈ cube := by
  rw [cube_iff,Prod.norm_mk,Real.norm_eq_abs,abs_neg,abs_one,max_eq_left m]

theorem box_ends (m : x ∈ box) (i : x.1 = 1 ∨ x.1 = -1) :
    ∃ y ∈ slab, x = (1,y) ∨ x = (-1,y) :=
  ⟨_,(box_iff.mp m).2,i.imp (fun e => Prod.ext e rfl) (fun e => Prod.ext e rfl)⟩

structure Solid (H : Space ≃ₜ R3) (R : Domain → Sphere) (L O : Set Sphere)
    (d e : Plane → R3) (s : ℝ) : Prop where
  fit : Fit R Tube (closure L ∪ closure O)
  parts : Twins H (R ∘ east) (R ∘ west) L O d e s

theorem Twins.congr (q : Twins H F G₀ L O d e s)
    (i : EqOn (R ∘ east) F box) (j : EqOn (R ∘ west) G₀ box) : Solid H R L O d e s := by
  have step {J K : R3 → Sphere} {V : Set Sphere} (p : Fill H J V) (a : EqOn K J box) :
      Fill H K V := by
    obtain ⟨f,k,b⟩ := p.formulas
    exact ⟨p.full.congr a.symm,p.inside.congr (a.symm.mono ball_subset_closedBall),
      f,k,(a.mono cube_box).trans b⟩
  have t : Twins H (R ∘ east) (R ∘ west) L O d e s :=
    ⟨q.sign,step q.first i,step q.second j,
      fun z m => ⟨(i (cube_box (top_mem m))).trans (q.start z m).1,
        (j (cube_box (top_mem m))).trans (q.start z m).2⟩,
      fun z m => ⟨(i (cube_box (bottom_mem m))).trans (q.finish z m).1,
        (j (cube_box (bottom_mem m))).trans (q.finish z m).2⟩,q.meet⟩
  refine ⟨?_,t⟩
  have k := isCompact_closedBall (0:R3) 1
  have a : Fit R (east '' box) (closure L) :=
    (t.first.full.comp (east_fit.inverse k)).congr (by
      rintro _ ⟨x,m,rfl⟩
      simp only [comp_apply,east_fit.left m])
  have b : Fit R (west '' box) (closure O) :=
    (t.second.full.comp (west_fit.inverse k)).congr (by
      rintro _ ⟨x,m,rfl⟩
      simp only [comp_apply,west_fit.left m])
  rw [tube_eq]
  apply a.union b (k.image east_cont).isClosed (k.image west_cont).isClosed
  rw [t.meet]
  have end_pt {x : R3} (p : x ∈ cube) (l : |x.1| = 1) :
      east x ∈ (east '' box) ∩ (west '' box) :=
    ⟨mem_image_of_mem _ (cube_box p),⟨x,cube_box p,(shared l x.2).symm⟩⟩
  rintro x (⟨_,⟨z,v,rfl⟩,rfl⟩|⟨_,⟨z,v,rfl⟩,rfl⟩)
  · exact ⟨_,end_pt (top_mem v) abs_one,(t.start z v).1⟩
  have h : mirror s z ∈ slab := (mirror_norm t.sign z).trans_le v
  exact ⟨_,end_pt (bottom_mem h) (by norm_num),by
    simpa only [comp_apply,mirror_eq t.sign] using (t.finish _ h).1⟩

theorem Trim.solid (q : Trim K H S I O L P a b d e M) :
    ∃ R s, Solid H R L O d e s := by
  classical
  obtain ⟨F,G,s,p⟩ := q.twins
  let R (x : Domain) := if x ∈ east '' box then F (invFunOn east box x)
    else G (invFunOn west box x)
  have i : EqOn (R ∘ east) F box := by
    intro x m
    simp only [comp_apply,R,ite_eq_left (mem_image_of_mem east m),east_fit.left m]
  refine ⟨R,s,p.congr i ?_⟩
  intro y n
  by_cases t : west y ∈ east '' box
  · obtain ⟨x,m,e⟩ := t
    obtain ⟨rfl,l⟩ := ends_only m n e
    change R (west x) = _
    rw [← e,show R (east x) = F x from i m]
    obtain ⟨z,r,rfl|rfl⟩ := box_ends m l
    · exact (p.start z r).1.trans (p.start z r).2.symm
    exact (p.finish z r).1.trans (p.finish z r).2.symm
  simp only [comp_apply,R,ite_eq_right t,west_fit.left n]

end
end Tame.Subdivision

end
