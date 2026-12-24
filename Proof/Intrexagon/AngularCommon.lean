module

public import Intrexagon.AngularMidpoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Angle
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k x y u v w r s : ℝ} {F V : Set ℝ} {A B : Pt}
  {C U : Set Pt}
open Graph
namespace Axis
variable {F G : Axis} {σ : ℝ}

def PlacedOn (F : Axis) (J : Camera) (K : Knot) (t p i σ : ℝ) :=
  SignedSide (look J F.a F.b) K t p i F.g (σ*F.σ)

theorem PlacedOn.strict (h : F.PlacedOn J K t p i σ) (k : F.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (f : front J K p i) (n : σ ≠ 0) :
    ∀ᶠ u in 𝓝 i, proj J K t u ∉ C → σ*factor J K t p u * F.gap (proj J K t u) < 0 := by
  have c : Tendsto (proj J K t) (𝓝 i) (𝓝 (proj J K t p)) := m.2 ▸ angle_ct m.1
  filter_upwards [h,(k.round.comp c).eventually (eventually_mem_set.mpr self_mem_nhdsWithin),
    (depth_ct J K t).continuousAt.eventually_ne m.1,(f.near tendsto_const_nhds tendsto_id).1]
    with u e v b a y
  have g : F.gap (proj J K t u) ≠ 0 := by
    intro d
    have p := F.split (proj J K t u)
    rw [d,zero_smul,add_zero] at p
    exact y (p.symm ▸ (show F.round (proj J K t u) ∈ C from v))
  have b' : factor J K t p u ≠ 0 := mul_ne_zero b a.pos.ne'
  refine lt_of_le_of_ne ?_ (mul_ne_zero (mul_ne_zero n b') g)
  apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero F.sign)
  rw [gap,pow_two,mul_assoc,div_mul_eq_mul_div,← mul_assoc _ F.σ F.σ,mul_div_cancel_right₀ _ F.sign]
  rw [proj_look] at e
  change σ*F.σ*factor J K t p u*_ ≤ 0 at e
  linarith only [e]

theorem Shows.same_side (h : F.Shows C (proj J K t p)) (k : G.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (f : front J K p i) (n : σ ≠ 0)
    (u : F.PlacedOn J K t p i σ) (v : G.PlacedOn J K t p i σ)
    (x : ¬ OnCone J K t C i) : F.Agrees G C (proj J K t p) := by
  have c : Tendsto (proj J K t) (𝓝 i) (𝓝 (proj J K t p)) := m.2 ▸ angle_ct m.1
  apply h.agree k
  apply c.frequently
  refine ((not_eventually.mp x).and_eventually
    ((u.strict h m f n).and (v.strict k m f n))).mono ?_
  intro j r
  have a := mul_pos_of_neg_of_neg (r.2.1 r.1) (r.2.2 r.1)
  apply pos_of_mul_pos_right _ (sq_nonneg (σ*factor J K t p j))
  linarith only [a]

def flip (F : Axis) : Axis := ⟨F.a,F.b,F.g,-F.σ,F.nz,neg_ne_zero.mpr F.sign⟩

theorem Agrees.not_flip (h : F.Agrees G C A) (f : F.Shows C A) (m : A ∈ C) :
    ¬ F.Agrees G.flip C A := by
  rintro ⟨V,u,v⟩
  obtain ⟨U,k,l⟩ := h
  obtain ⟨B,d,s,t⟩ := (f.near.and_eventually (inter_mem u k)).exists
  have a := v A (mem_of_mem_nhdsWithin m u) B s d
  have b := l A (mem_of_mem_nhdsWithin m k) B t d
  rw [col_eq G.flip] at a
  rw [col_eq G] at b
  simp only [flip,neg_mul,mul_neg] at a
  linarith

theorem Shows.opposite (h : F.Shows C (proj J K t p)) (k : G.Shows C (proj J K t p))
    (m : SameAngle J K t p i) (f : front J K p i) (n : σ ≠ 0)
    (u : F.PlacedOn J K t p i σ) (v : G.PlacedOn J K t p i (-σ))
    (w : F.Agrees G C (proj J K t p)) (a : proj J K t p ∈ C) : OnCone J K t C i := by
  by_contra x
  have l : G.flip.PlacedOn J K t p i σ := by
    simpa only [PlacedOn,flip,neg_mul,mul_neg] using v
  exact w.not_flip h a (h.same_side (G := G.flip) k m f n u l x)

end Axis
end
end Tame.Angle

end
