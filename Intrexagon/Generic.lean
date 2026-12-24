module

public import Intrexagon.Supports
public import Intrexagon.ViewSet

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Filter Topology Set
noncomputable section

def Clean (X L : ℝ → ℝ) (𝒮 : Set (Set ℝ)) (p : ℝ) :=
  ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, ∀ w ∈ exceptional X L S T, value X L w p ≠ 0

def Faithful (J : Camera) := ∀ i : Space, J.L i = 0 → J.X i = 0 → J.Y i = 0 → i = 0

variable {X L : ℝ → ℝ} {𝒮 : Set (Set ℝ)} {C I S T : Set ℝ} {K : Knot} {J : Camera}
  {w : Line} {u v p : ℝ}

theorem Clean.one (h : Clean X L 𝒮 p) (s : S ∈ 𝒮) (t : T ∈ 𝒮)
    (vp : value X L w p = 0) (ne : L u ≠ L v)
    (us : u ∈ S) (vt : v ∈ T) (vu : value X L w u = 0) (vv : value X L w v = 0) :
    Varies X L w S u ∨ Varies X L w T v := by
  by_contra! bad
  have a : Touch X L w S u := ⟨us,vu,bad.1⟩
  have b : Touch X L w T v := ⟨vt,vv,bad.2⟩
  rcases ne.lt_or_gt with lt|gt
  · exact h S s T t w ⟨u,v,lt,a,b⟩ vp
  · exact h T t S s w ⟨v,u,gt,b,a⟩ vp

theorem clean_generic (cX : Continuous X) (cL : Continuous L) (f : 𝒮.Countable)
    (miss : ∀ w, Dense {p : C | value X L w p ≠ 0}) :
    ∀ᶠ p : C in residual C, Clean X L 𝒮 p := by
  unfold Clean
  refine (eventually_countable_ball f).mpr fun S _ =>
    (eventually_countable_ball f).mpr fun T _ =>
      (eventually_countable_ball (exceptional_countable X cL S T)).mpr fun z _ => ?_
  have c : Continuous (fun p : C => value X L z p) :=
    ((cX.comp continuous_subtype_val).sub
      (continuous_const.mul (cL.comp continuous_subtype_val))).sub continuous_const
  exact residual_of_dense_open (isOpen_ne_fun c continuous_const) (miss z)

theorem Faithful.direction (f : Faithful J) (m : ℝ) :
    ∃ n : Space, ∀ i : Space, J.Y i = 0 → J.X i = m * J.L i → J.L i • n = i := by
  by_cases h : ∃ u, J.Y u = 0 ∧ J.X u = m * J.L u ∧ J.L u ≠ 0
  · obtain ⟨u,y,x,nz⟩ := h
    refine ⟨(J.L u)⁻¹ • u,?_⟩
    intro i iy ix
    apply sub_eq_zero.mp
    apply f
    · simp only [map_sub,map_smul,smul_eq_mul]
      field_simp; ring
    · simp only [map_sub,map_smul,smul_eq_mul,x,ix]
      field_simp; ring
    · simp [y,iy]
  · refine ⟨0,?_⟩
    intro i y x
    have z : J.L i = 0 := by_contra fun ne => h ⟨i,y,x,ne⟩
    have eq := f i z (by rw [x,z,mul_zero]) y
    rw [eq,smul_zero]

theorem Faithful.miss (f : Faithful J) (views : View.ViewSet K I C)
    (flat : ∀ u ∈ C, J.Y (K.curve u) = J.Y (K.curve p)) (w : Line) :
    Dense {q : C | value (J.X ∘ K.curve) (J.L ∘ K.curve) w q ≠ 0} := by
  intro q
  rw [mem_closure_iff]
  intro W op mem
  obtain ⟨U,uo,rfl⟩ := isOpen_induced_iff.mp op
  by_cases hit : value (J.X ∘ K.curve) (J.L ∘ K.curve) w q = 0
  · obtain ⟨n,dn⟩ := f.direction w.1
    obtain ⟨u,⟨uu,uc⟩,off⟩ := views.off U uo ⟨q,mem,q.property⟩ (K.curve q) n
    refine ⟨⟨u,uc⟩,uu,?_⟩
    intro eq
    apply off
    apply Submodule.mem_span_singleton.mpr
    refine ⟨_,dn _ ?_ ?_⟩
    · rw [map_sub,flat _ uc,flat _ q.property,sub_self]
    · change value (J.X ∘ K.curve) (J.L ∘ K.curve) w u = 0 at eq
      simp only [value,Function.comp_apply] at hit eq
      rw [map_sub,map_sub]
      linarith only [hit,eq]
  · exact ⟨q,mem,hit⟩

end
end Tame.Support

end
