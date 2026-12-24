module

public import Intrexagon.OrientationChart
public import Intrexagon.BankSign

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Orientation
open Set Function Topology Filter Metric WeakSakuma Poly Sides
open scoped OnePoint
noncomputable section
variable {x y z v : R3} {U W D : Set R3} {A B : Piece} {L M : Test} {f g : R3 → R3} {r t s : ℝ}
variable {S : Set R3} {φ : R3 → ℝ} {h k : R3 → R3}

def side (x : R3) := Sides.dir (1-‖x‖)

theorem signed_side (x : R3) : Signed cube side x := by
  obtain ⟨φ,w,p,q⟩ := (Banks.model (0:R3)).sign
  have j := Banks.open_sign OnePoint.isOpenEmbedding_coe w x
  rw [Banks.rimAt,OnePoint.coe_injective.preimage_image] at j
  apply j.congr
  filter_upwards with y
  change φ ↑y = Sides.dir (1-‖y‖)
  rcases lt_trichotomy ‖y‖ 1 with m|m|m
  · rw [dir_pos (sub_pos.mpr m)]
    exact p _ ⟨y,by simpa,rfl⟩
  · rw [m,sub_self,dir_zero]
    exact ((w _).1 ⟨y,by simpa,rfl⟩).1
  rw [dir_neg (sub_neg.mpr m)]
  exact q _ (by rw [Banks.farAt,mem_compl_iff,OnePoint.coe_injective.mem_set_image]; simpa)

structure Extension (f : R3 → R3) (φ : R3 → ℝ) (h : R3 → R3) (D : Set R3) : Prop where
  cont : ContinuousOn h D
  inj : InjOn h D
  pl : Form D h
  trace : ∀ y ∈ D, y ∈ cube → h y = f y
  sides : ∀ y ∈ D, φ (h y) = side y

theorem Extension.mono (a : Extension f φ h D) (n : U ⊆ D) : Extension f φ h U :=
  ⟨a.cont.mono n,a.inj.mono n,a.pl.mono n,fun _ m => a.trace _ (n m),fun _ m => a.sides _ (n m)⟩

theorem extend (p : Param f S) (q : ∀ y, Signed S φ y) (m : x ∈ cube) :
    ∃ D ∈ 𝓝 x, ∃ h, Extension f φ h D := by
  obtain ⟨E,b,e,k,w⟩ := cube_round.level_at signed_side m
  obtain ⟨G,B,g,K,W⟩ := p.round.level_at q (p.sub m)
  let a (y : R3) := E.symm (0,(E y).2)
  have c : Continuous a := E.symm.continuous.comp (continuous_const.prodMk E.continuous.snd)
  have ax : a x = x := E.symm_apply_eq.mpr (by rw [e]; rfl)
  have am : ∀ᶠ y in 𝓝 x, a y ∈ cube := by
    have t := c.tendsto x
    rw [ax] at t
    filter_upwards [t.eventually k] with y r
    exact r.mpr (by simp [a])
  have C : Tendsto (fun y => f (a y)) (𝓝 x) (𝓝 (f x)) := by
    exact Tendsto.comp (p.cont x m) (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [ax] using c.tendsto x,am⟩)
  let l (y : R3) := ((E y).1,(G (f (a y))).2)
  let h := G.symm ∘ l
  have H : Tendsto h (𝓝 x) (𝓝 (f x)) := by
    have t : Tendsto l (𝓝 x) (𝓝 (G (f x))) := by
      have t := (E.continuous.fst.tendsto x).prodMk_nhds ((G.continuous.snd.tendsto _).comp C)
      rw [e,g] at t
      rw [g]
      exact t
    simpa only [Homeomorph.symm_apply_apply] using (G.symm.continuous.tendsto _).comp t
  have loc : ∀ᶠ y in 𝓝 x,
      a y ∈ cube ∧ (G (f (a y))).1 = 0 ∧ (y ∈ cube → h y = f y) ∧ φ (h y) = side y := by
    filter_upwards [am,C.eventually K,H.eventually W,k,w] with y i j r d v
    have z := j.mp (p.sub i)
    have u : G (h y) = l y := G.apply_symm_apply _
    refine ⟨i,z,?_,r.trans ?_⟩
    · intro n
      have t : a y = y := E.symm_apply_eq.mpr (Prod.ext (d.mp n).symm rfl)
      apply G.injective
      rw [u]
      unfold l
      rw [d.mp n,t]
      rw [t] at z
      exact Prod.ext z.symm rfl
    rw [u,v]
  obtain ⟨r,j,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp loc
  let D := closedBall x r
  have u : IsCompact D := isCompact_closedBall _ _
  have v : MapsTo a D cube := fun _ y => (t y).1
  have A : Form D a := by
    let z (y : R3) : R3 := (0,(E y).2)
    have d : Continuous z := continuous_const.prodMk E.continuous.snd
    have s : Form D E := b.1 _ u
    exact Form.comp (show Form (z '' D) E.symm from b.2 _ (u.image d))
      ((Writes.const D id _).prod s.snd) (mapsTo_image z _)
  have F := p.cont.comp c.continuousOn v
  have R : ContinuousOn l D := E.continuous.fst.continuousOn.prodMk
    (G.continuous.comp_continuousOn F).snd
  have J : Form D E := b.1 _ u
  have M : Form S G := B.1 _ p.round.compact
  have Z : Form D l := J.fst.prod (M.comp (p.pl.comp A v) (p.sub.comp v)).snd
  refine ⟨D,closedBall_mem_nhds _ j,h,⟨G.symm.continuous.comp_continuousOn R,?_,
    Form.comp (y := l) (show Form (l '' D) G.symm from B.2 _ (u.image_of_continuousOn R))
      Z (mapsTo_image _ _),fun _ n => (t n).2.2.1,fun _ n => (t n).2.2.2⟩⟩
  intro y n z o e
  obtain ⟨l₁,l₂⟩ := Prod.mk.inj (G.symm.injective e)
  have Y := p.inj (v n) (v o) (G.injective (Prod.ext
    ((t n).2.1.trans (t o).2.1.symm) l₂))
  exact E.injective (Prod.ext l₁ (Prod.mk.inj (E.symm.injective Y)).2)

end
end Tame.Orientation

end
