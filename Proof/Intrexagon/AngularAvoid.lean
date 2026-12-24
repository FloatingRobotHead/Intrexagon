module

public import Intrexagon.AngularEnvelopeBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b d i j k x y z u v w r s L : ℝ} {D F : Set ℝ}
  {A B : Pt} {C : Set Pt}
open Graph Level Turn Stack
variable {l : ℝ}

def Safe (f : ℝ → Strip) (u v : Pt) (x y d : ℝ) :=
  (f y).1 < (f x).1 → 0 ≤ d → (f y).2 = (f x).2 + d • v →
    d = 0 ∧ (f x).2 = u

def WeakReturn (J : Camera) (K : Knot) (t p i : ℝ) (C : Set Pt) :=
  Bond J K p t i ∧ ¬ OrdinaryFull J K p t i ∧ OnCone J K t C i

theorem Scene.safe (s : Scene J K t D C p) {F : Axis}
    (h : F.Shows C (proj J K t p)) (g : F.Curved (proj J K t p))
    (cf : ∃ᶠ k in 𝓝 t, WeakReturn J K t p k C)
    (b : Bond J K p t i) (on : OnCone J K t C i)
    (d : j = t ∨ Bond J K p t j ∧ F.PlacedOn J K t p j 1) :
    ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((i,j),(0:ℝ)),
      Safe (Chord.image J K p) (proj J K p t) F.axis q.1.1 q.1.2 q.2 := by
  let A := proj J K t p
  have m := angle_higher s.world.faithful s.neg b
  let L := 𝓝 ((i,j),(0:ℝ))
  let B := fun q : (ℝ × ℝ) × ℝ =>
    proj J K t q.1.1 + (q.2 / factor J K t p q.1.1) • F.axis
  have x : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.1) L (𝓝 i) :=
    (continuous_fst.fst).tendsto _
  have y : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.1.2) L (𝓝 j) :=
    (continuous_fst.snd).tendsto _
  have v : Tendsto (fun q : (ℝ × ℝ) × ℝ => q.2) L (𝓝 0) := continuous_snd.tendsto _
  have u := factor_cont tendsto_const_nhds x b.high t
  have neg := factor_negative s.neg b.high b.lt
  have ct : Tendsto B L (𝓝 A) := by
    have k := ((angle_ct m.1).tendsto.comp x).add ((v.div u neg.ne).smul_const F.axis)
    rw [zero_div,zero_smul,add_zero,m.2] at k
    exact k
  have a : ∀ᶠ q in L, alt J K p q.1.2 < alt J K p q.1.1 → F.gap (B q) ≤ 0 →
      proj J K p q.1.2 = A + factor J K t p q.1.1 • (B q-A) → B q = A := by
    rcases d with e|⟨d,n⟩
    · subst j
      exact ((y.prodMk_nhds (ct.prodMk_nhds u)).eventually
        (s.blocks_tip h g b cf)).mono fun _ w _ => w
    filter_upwards [y.eventually (s.blocks_other h g d n),
      (b.high.near tendsto_const_nhds x).1,(d.high.near tendsto_const_nhds y).1]
      with q w f g k
    exact w _ (factor_lt s.neg g f k) _
  filter_upwards [a,x.eventually ((GraphAt.on_cone h m).mp on),u.eventually (gt_mem_nhds neg),
    (b.high.near tendsto_const_nhds x).1,x.eventually ((depth_ct J K t).continuousAt.eventually_ne m.1)]
    with q a e z f d l k r
  have e' : F.gap (proj J K t q.1.1) = 0 := by
    rw [proj_look] at e
    exact (F.gap_zero _).mpr e
  have gn : F.gap (B q) = q.2 / factor J K t p q.1.1 := by
    dsimp only [B]
    rw [F.add_gap,e',zero_add]
  have lt : factor J K t p q.1.1 < 0 := z
  have eq : B q = A := by
    apply a l (gn.trans_le (div_nonpos_of_nonneg_of_nonpos k lt.le))
    change proj J K p q.1.2 = proj J K p q.1.1 + q.2 • F.axis at r
    rw [r,read s.neg.ne d f]
    dsimp only [A,B]
    rw [add_sub_right_comm,smul_add,smul_smul,mul_div_cancel₀ _ lt.ne,add_assoc]
  rw [eq,(F.gap_zero A).mpr ((GraphAt.graph h).self_of_nhdsWithin s.angle)] at gn
  have zero := (div_eq_zero_iff.mp gn.symm).resolve_right lt.ne
  refine ⟨zero,?_⟩
  change proj J K p q.1.1 = proj J K p t
  dsimp only [B,A] at eq
  rw [zero,zero_div,zero_smul,add_zero] at eq
  rw [read s.neg.ne d f,eq,sub_self,smul_zero,add_zero,center s.neg]

end
end Tame.Angle

end
