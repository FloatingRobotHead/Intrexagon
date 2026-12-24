module

public import Intrexagon.Records

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology MeasureTheory
open scoped NNReal
noncomputable section

variable {X : Type} [MetricSpace X] {D A : Set X} {f : X → ℝ} {g : ℝ → ℝ}
  {x : X} {u v : ℝ}

abbrev Test (X : Type) := ℕ × X × X

def atMark (D : Set X) (x : X) : Filter (Test X) :=
  (atTop : Filter ℕ) ×ˢ 𝓝[D] x ×ˢ 𝓝[D] x

theorem Repeats.matching (a : Repeats A f x) (ad : A ⊆ D)
    {d : ℕ → ℝ} (h : Tendsto d atTop (𝓝 0)) :
    ∃ᶠ q in atMark D x, q.2.1 ∈ A ∧ q.2.2 ∈ A ∧ f q.2.1 - f q.2.2 = d q.1 := by
  apply frequently_iff.mpr
  intro U hu
  obtain ⟨B,b,W,w,e⟩ := mem_prod_iff.mp hu
  obtain ⟨S,s,T,t,i⟩ := mem_prod_iff.mp w
  obtain ⟨V,mv,sv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (inter_mem s t)
  obtain ⟨n,nb,r,p,y,j,dn⟩ := ((eventually_mem_set.mpr b).and
    (h.eventually (a V mv))).exists
  exact ⟨(n,r,y),e ⟨nb,i ⟨(sv ⟨p.2,ad p.1⟩).1,(sv ⟨j.2,ad j.1⟩).2⟩⟩,p.1,j.1,dn⟩

def Shift (D : Set X) (f : X → ℝ) (g : ℝ → ℝ) (x : X) (u v : ℝ) :=
  ∃ (M : ℝ) (δ : ℕ → ℝ) (U V : Test X → ℝ),
    Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ n in atTop, 0 < δ n) ∧
    Tendsto U (atMark D x) (𝓝 u) ∧ Tendsto V (atMark D x) (𝓝 v) ∧
    ∀ᶠ q in atMark D x,
      g (f q.2.1) - g (f q.2.2) + δ q.1 * V q ≤
        M * |f q.2.1 - f q.2.2 + δ q.1 * U q|

theorem Shift.forces (s : Shift D f g x u v) (a : Repeats A f x) (ad : A ⊆ D)
    (m : ℝ) (lo : ∀ i ∈ A, ∀ j ∈ A, ∀ r : ℝ, 0 < r → f i - f j = r * (-u) →
      m * (f i - f j) ≤ g (f i) - g (f j)) : v ≤ m*u := by
  obtain ⟨M,δ,U,V,d,p,h,k,e⟩ := s
  have step : Tendsto (fun n => δ n * -u) atTop (𝓝 0) := by
    simpa only [zero_mul] using d.mul_const (-u)
  have many := a.matching ad step
  by_contra! high
  have lim : Tendsto (fun q => M * |U q - u|) (atMark D x) (𝓝 0) := by
    simpa only [sub_self,abs_zero,mul_zero] using ((h.sub_const u).abs.const_mul M)
  have bad := lim.eventually_lt (k.sub_const (m*u)) (sub_pos.mpr high)
  have pos : ∀ᶠ q in atMark D x, 0 < δ q.1 := tendsto_fst.eventually p
  obtain ⟨q,⟨i,j,dq⟩,l,u',lt⟩ := (many.and_eventually (e.and (pos.and bad))).exists
  have lower := lo _ i _ j _ u' dq
  rw [dq] at lower l
  have rewrite : δ q.1 * -u + δ q.1 * U q = δ q.1 * (U q-u) := by ring
  rw [rewrite,abs_mul,abs_of_pos u'] at l
  have strict := mul_lt_mul_of_pos_left lt u'
  linarith only [lower,l,strict]

def Opposed (D : Set X) (f : X → ℝ) (g : ℝ → ℝ) (A B C : ℝ) :=
  ∀ x ∈ D, ∃ d : ℝ, d ≠ 0 ∧
    Shift D f g x (d * (C * f x - A)) (d * (C * g (f x) - B)) ∧
    Shift D f g x (-(d * (C * f x - A))) (-(d * (C * g (f x) - B)))

end
end Tame.Graph

end
