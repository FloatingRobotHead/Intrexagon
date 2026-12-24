module

public import Tame.FiveContacts
public import MarkerSigns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Filter Topology Available
noncomputable section

def rate (e f g : ℝ) (v : Coeff) := v.2.1*g + v.2.2.1*f - v.2.2.2*e

private theorem Partner.direction {h : ℝ → ℝ} {s i j k t : ℝ} {b : Bool}
    {d : Coeff} (p : Partner b h s i j k t) (pos : tailPos d) :
    ∃ E F G T : ℝ, Available h s i E ∧ Available h s j F ∧ Available h s k G ∧
      Available h s t T ∧ (if b then 0 < rate E F G d - T else rate E F G d - T < 0) := by
  obtain ⟨dz,dw,da⟩ := pos
  cases b <;> simp only [Partner,Bool.false_eq_true,ite_false,ite_true] at p ⊢
  · rcases p with pe | pf | pg | pt
    · exact ⟨1,0,0,0,up pe zero_lt_one,stay j,stay k,stay t,by simp [rate,da]⟩
    · exact ⟨0,-1,0,0,stay i,down pf,stay k,stay t,by simp [rate,dw]⟩
    · exact ⟨0,0,-1,0,stay i,stay j,down pg,stay t,by simp [rate,dz]⟩
    · exact ⟨0,0,0,1,stay i,stay j,stay k,up pt zero_lt_one,by simp [rate]⟩
  · rcases p with ne | pf | pg | nt
    · exact ⟨-1,0,0,0,down ne,stay j,stay k,stay t,by simp [rate,da]⟩
    · exact ⟨0,1,0,0,stay i,up pf zero_lt_one,stay k,stay t,by simp [rate,dw]⟩
    · exact ⟨0,0,1,0,stay i,stay j,up pg zero_lt_one,stay t,by simp [rate,dz]⟩
    · exact ⟨0,0,0,-1,stay i,stay j,stay k,down nt,by simp [rate]⟩

def strictRates (v d : Coeff) (x y : ℝ) : Prop :=
  0 < x ∧ x*d.2.1 > y*v.2.1

private theorem strict_open :
    IsOpen {p : ℝ × ℝ × Coeff × Coeff | strictRates p.2.2.1 p.2.2.2 p.1 p.2.1} := by
  simp only [strictRates, gt_iff_lt, Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

theorem rates_near {h : ℝ → ℝ} {s i j k t : ℝ} {b : Bool} {v d : Coeff} {e f g u q : ℝ}
    (p : Partner b h s i j k t) (core : markerCore v d)
    (ae : Available h s i e) (af : Available h s j f)
    (ag : Available h s k g) (au : Available h s t u)
    (zero : rate e f g d = u) (good : 0 < rate e f g v - q) :
    ∃ E F G T : ℝ, Available h s i E ∧ Available h s j F ∧ Available h s k G ∧
      Available h s t T ∧ ∀ᶠ c : Coeff × Coeff in 𝓝 (v,d), ∀ ε : ℝ, 0 < ε →
        c.1.1 = ε * (rate E F G c.1 - q) → c.2.1 = ε * (rate E F G c.2 - T) →
        0 < c.1.1 ∧ (if b then Model.Ordered (cols c.1 c.2)
          else Model.Ordered (cols (swapV c.1) (swapD c.1 c.2))) := by
  obtain ⟨E,F,G,U,be,bf,bg,bu,dir⟩ := p.direction core.2.1
  let x (r : ℝ) (v : Coeff) := rate (e+E*r) (f+F*r) (g+G*r) v
  have init : strictRates v d (x 0 v - q) (x 0 d - (u+U*0)) := by
    simp only [x,mul_zero,add_zero,zero,sub_self]
    exact ⟨good,by simpa using mul_pos good core.2.1.1⟩
  have c : Continuous (fun r => (x r v - q,x r d - (u+U*r),v,d)) := by
    unfold x rate
    fun_prop
  have sep : ∀ᶠ r in 𝓝 (0:ℝ), strictRates v d (x r v - q) (x r d - (u+U*r)) :=
    c.continuousAt (strict_open.mem_nhds init)
  obtain ⟨r,strict,hr⟩ :=
    ((sep.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  change 0 < r at hr
  refine ⟨_,_,_,_,ae.perturb be hr,af.perturb bf hr,ag.perturb bg hr,au.perturb bu hr,?_⟩
  have side : if b then 0 < x r d - (u+U*r) else x r d - (u+U*r) < 0 := by
    rw [show x r d - (u+U*r) = (rate E F G d - U)*r by
      rw [← zero]; unfold x rate; ring]
    cases b
    · exact mul_neg_of_neg_of_pos dir hr
    · exact mul_pos dir hr
  have c' : Continuous (fun p : Coeff × Coeff => (x r p.1 - q,x r p.2 - (u+U*r),p)) := by
    unfold x rate
    fun_prop
  have sc : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d),
      strictRates p.1 p.2 (x r p.1 - q) (x r p.2 - (u+U*r)) :=
    c'.continuousAt (strict_open.mem_nhds strict)
  have ss : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d),
      if b then 0 < x r p.2 - (u+U*r) else x r p.2 - (u+U*r) < 0 := by
    cases b
    · exact c'.snd.fst.continuousAt.eventually_lt_const side
    · exact c'.snd.fst.continuousAt.eventually_const_lt side
  have co : ∀ᶠ p : Coeff × Coeff in 𝓝 (v,d), markerCore p.1 p.2 := core_open.mem_nhds core
  filter_upwards [sc,ss,co] with p hp direction ok ε he eqv eqd
  have pv : 0 < p.1.1 := by rw [eqv]; exact mul_pos he hp.1
  refine ⟨pv,?_⟩
  cases b
  · exact swap_order ok pv (by rw [eqd]; exact mul_neg_of_pos_of_neg he direction)
  · apply direct_order _ (by rw [eqd]; exact mul_pos he direction)
    refine ⟨ok,pv,?_⟩
    rw [eqv,eqd,mul_assoc,mul_assoc]
    exact mul_lt_mul_of_pos_left hp.2 he

end
end Tame.Triangle

end
