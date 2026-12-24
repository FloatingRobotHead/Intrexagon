module

public import PairShear
public import Tame.TorusLift
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PairArc
open Set Topology Function
noncomputable section

def wave (t : ℝ) := min (4*t-1) (3-4*t)

theorem shear_graph (u : ℝ → E) (cu : Continuous u) (per : Periodic u 1)
    (inj : Set.InjOn (Prod.snd ∘ u) (Ico 0 1)) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      f (-1) = g (-1) ∧ f 1 = g 1 ∧ (∀ x ∈ Ioo (-1:ℝ) 1, f x ≠ g x) ∧
      Motion (range u) (curve f g) := by
  let a := fun t : ℝ => (t+1)/4
  let b := fun t : ℝ => 1 - (t+1)/4
  let f := fun t => (u (a t)).2
  let g := fun t => (u (b t)).2
  have cut (t : ℝ) : u (Int.fract t) = u t := by
    simpa only [Int.fract,mul_one] using per.sub_int_mul_eq (x := t) ⌊t⌋
  have rng : range u = u '' Icc 0 1 := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    exact ⟨Int.fract t,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,cut t⟩
  refine ⟨f,g,by unfold f a; fun_prop,by unfold g b; fun_prop,?_,?_,?_,?_⟩
  · simpa [f,g,a,b] using congrArg Prod.snd (per 0).symm
  · unfold f g a b
    norm_num
  · intro x hx e
    have lt := hx.1
    have gt := hx.2
    have k : a x = b x := inj ⟨by unfold a; linarith,by unfold a; linarith⟩
      ⟨by unfold b; linarith,by unfold b; linarith⟩ e
    unfold a b at k
    linarith
  let v (t : Time) := u t.val
  let h : C(Time,ℝ) := ⟨fun x => wave x.val,by unfold wave; fun_prop⟩
  have repr (x : Time) : ∃ t ∈ Ico (0:ℝ) 1, v x = u t ∧ h x = wave t := by
    rcases x.property.2.eq_or_lt with e|lt
    · exact ⟨0,⟨le_rfl,zero_lt_one⟩,by simp [v,e,show u 1 = u 0 by simpa using per 0],
        by change wave x.val = wave 0; rw [e]; norm_num [wave]⟩
    exact ⟨x.val,⟨x.property.1,lt⟩,rfl,rfl⟩
  have same (x y : Time) (e : (v x).2 = (v y).2) :
      h x - (v x).1 = h y - (v y).1 := by
    obtain ⟨s,hs,es,bs⟩ := repr x
    obtain ⟨t,ht,et,bt⟩ := repr y
    rw [es,et] at e
    rw [es,et,bs,bt,show s = t from inj hs ht e]
  obtain ⟨H,c,d,i,he⟩ := Diagram.translate_height (u := v) (cu.comp continuous_subtype_val) h same
  have val (t) (ht : t ∈ Icc (0:ℝ) 1) : H 1 (u t) = (wave t,(u t).2) := he ⟨t,ht⟩
  refine ⟨H,c,d,i,?_⟩
  rw [rng,image_image]
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    simp only [val t ht]
    change wave t ∈ Icc (-1:ℝ) 1 ∧ ((u t).2 = f (wave t) ∨ (u t).2 = g (wave t))
    rw [wave]
    obtain ⟨lo,hi⟩ := ht
    rcases le_total (4*t-1) (3-4*t) with h1|h2
    · rw [min_eq_left h1]
      refine ⟨⟨by linarith,by linarith⟩,Or.inl ?_⟩
      unfold f a
      rw [show (4*t-1+1)/4 = t by ring]
    rw [min_eq_right h2]
    refine ⟨⟨by linarith,by linarith⟩,Or.inr ?_⟩
    unfold g b
    rw [show 1-(3-4*t+1)/4 = t by ring]
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ Icc (-1:ℝ) 1 at hx
  obtain ⟨lo,hi⟩ := hx
  change y = f x ∨ y = g x at hy
  rcases hy with rfl|rfl
  · have mem : a x ∈ Icc (0:ℝ) 1 := by unfold a; constructor <;> linarith
    refine ⟨a x,mem,?_⟩
    simp only [val _ mem,wave]
    rw [min_eq_left (by unfold a; linarith),show 4*a x - 1 = x by unfold a; ring]
  have mem : b x ∈ Icc (0:ℝ) 1 := by unfold b; constructor <;> linarith
  refine ⟨b x,mem,?_⟩
  simp only [val _ mem,wave]
  rw [min_eq_right (by unfold b; linarith),show 3-4*b x = x by unfold b; ring]

end
end Tame.PairArc

end
