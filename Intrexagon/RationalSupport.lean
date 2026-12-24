module

public import Intrexagon.ThreeHeights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

def lev (J : Camera) (K : Knot) (a b : ℝ) (s : ℝ) :=
  a * J.X (K.curve s) + b * J.Y (K.curve s)

def ExcludesLines (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) (a b : ℝ) :=
  ∀ w ∈ exceptional (lev J K a b) (J.L ∘ K.curve) I I, a ≠ 0 ∨ w.1 ≠ 0 →
    value (lev J K a b) (J.L ∘ K.curve) w p ≠ 0

theorem excludes_lines (I : Set ℝ) (a b : ℝ) (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ)) :
    ∀ᶠ r in residual Y, ExcludesLines J K (ξ r) I a b := by
  have cl := J.L.continuous.comp K.continuous
  have cx : Continuous (lev J K a b) := (continuous_const.mul
    (J.X.continuous.comp K.continuous)).add (continuous_const.mul (J.Y.continuous.comp K.continuous))
  unfold ExcludesLines
  refine (eventually_countable_ball (exceptional_countable _ cl I I)).mpr ?_
  intro w _
  have cv : Continuous (fun i => value (lev J K a b) (J.L ∘ K.curve) w (ξ i)) :=
    ((cx.comp c).sub (continuous_const.mul (cl.comp c))).sub continuous_const
  filter_upwards [Generic.persists (isClosed_eq cv (continuous_const (y := 0)))] with r test ne m
  obtain ⟨ha,hm⟩ := avoid r a b w.1 (by
    filter_upwards [test m] with i hi
    change value (lev J K a b) (J.L ∘ K.curve) w (ξ i) = 0 at hi
    simp only [value,lev,Function.comp_apply,map_sub] at m hi ⊢
    linarith only [hi,m])
  exact ne.elim (fun h => h ha) (fun h => h hm)

def supportLine (J : Camera) (K : Knot) (p a b m : ℝ) : Line :=
  (m,lev J K a b p - m * J.L (K.curve p))

theorem supportValue {i : ℝ} (fi : front J K p i) (a b m : ℝ) :
    value (lev J K a b) (J.L ∘ K.curve) (supportLine J K p a b m) i =
      J.L (ray K p i) * (form a b (proj J K p i) - m) := by
  have d := ne_of_gt fi
  rw [form_apply]
  simp only [value,lev,supportLine,Function.comp_apply,proj,alt]
  field_simp
  simp only [ray,map_sub]
  ring

theorem support_touch {i a b m : ℝ} {I : Set ℝ} (fi : front J K p i) (mi : i ∈ I)
    (v : form a b (proj J K p i) = m)
    (z : ∀ᶠ j in 𝓝[I] i, m ≤ form a b (proj J K p j)) :
    Touch (lev J K a b) (J.L ∘ K.curve) (supportLine J K p a b m) I i := by
  refine ⟨mi,by rw [supportValue fi,v,sub_self,mul_zero],?_⟩
  intro d
  obtain ⟨j,⟨mj,l⟩,fj,k⟩ := (d.1.and_eventually
    (((fi.near tendsto_const_nhds tendsto_id).1).and (eventually_nhdsWithin_iff.mp z))).exists
  change front J K p j at fj
  rw [supportValue fj] at l
  exact l.not_ge (mul_nonneg (le_of_lt fj) (sub_nonneg.mpr (k mj)))

def NoTwins (J : Camera) (K : Knot) (p : ℝ) (I : Set ℝ) :=
  ∀ (a b : ℚ), (a:ℝ) ≠ 0 ∨ (b:ℝ) ≠ 0 →
    ∀ {x i : ℝ}, Bond J K p x i → ordinate J K p i ≠ 0 → x ∈ I → i ∈ I →
    (∀ᶠ j in 𝓝[I] i, form a b (proj J K p i) ≤ form a b (proj J K p j)) →
    (∀ᶠ j in 𝓝[I] x, form a b (proj J K p i) ≤ form a b (proj J K p j)) → False

theorem no_twins (I : Set ℝ) (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ)) :
    ∀ᶠ r in residual Y, NoTwins J K (ξ r) I := by
  unfold NoTwins
  refine eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b => ?_
  filter_upwards [excludes_lines I a b c avoid] with r clean n x i g nz mx mi vi vx
  let m := form a b (proj J K (ξ r) i)
  let w := supportLine J K (ξ r) a b m
  have ne : (a:ℝ) ≠ 0 ∨ w.1 ≠ 0 := by
    by_cases h : (a:ℝ) = 0
    · right
      change form a b (proj J K (ξ r) i) ≠ 0
      rw [form_apply,h,zero_mul,zero_add]
      exact mul_ne_zero (n.resolve_left (not_not.mpr h)) nz
    exact .inl h
  have tx := support_touch g.low mx (congrArg (form a b) g.same) vx
  have ti := support_touch g.high mi rfl vi
  apply clean w _ ne
  · simp only [value,w,supportLine,Function.comp_apply,sub_self]
  have dn : (J.L ∘ K.curve) x ≠ (J.L ∘ K.curve) i := by
    intro e
    apply g.lt.ne
    simp only [alt,Placed.ray,map_sub,show J.L (K.curve x) = J.L (K.curve i) from e]
  rcases dn.lt_or_gt with k|k
  · exact ⟨x,i,k,tx,ti⟩
  exact ⟨i,x,k,ti,tx⟩

def Corner (J : Camera) (K : Knot) (p i : ℝ) :=
  ∃ a b : ℚ, ((a:ℝ) ≠ 0 ∨ (b:ℝ) ≠ 0) ∧
    ∀ᶠ j in 𝓝 i, form a b (proj J K p i) ≤ form a b (proj J K p j)

def SeparateCorners (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ L R : ℚ, NoTwins J K p (Icc (L:ℝ) R)

theorem separate_corners (c : Continuous ξ)
    (avoid : Constrained J (K.curve ∘ ξ)) :
    ∀ᶠ r in residual Y, SeparateCorners J K (ξ r) :=
  eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
    no_twins _ c avoid

end
end Tame.Graph

end
