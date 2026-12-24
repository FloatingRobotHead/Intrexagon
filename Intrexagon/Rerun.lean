module

public import Intrexagon.ResidualTests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Generic
open Filter Set Topology TopologicalSpace
noncomputable section

variable {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A] {R : Y → A → Prop}

def Retest (R : Y → A → Prop) (q : Y) :=
  ∀ a, R q a → ∀ W ∈ 𝓝 a, ∀ S : Set Y, IsClosed S →
    (∀ p b, b ∈ W → R p b → p ∈ S) → S ∈ 𝓝 q

theorem retest [SecondCountableTopology A] (R : Y → A → Prop) :
    ∀ᶠ q in residual Y, Retest R q := by
  obtain ⟨B,c,_,base⟩ := exists_countable_basis A
  have each : ∀ᶠ q in residual Y, ∀ V ∈ B, q ∈ closure {p | ∃ b ∈ V, R p b} →
      closure {p | ∃ b ∈ V, R p b} ∈ 𝓝 q :=
    (eventually_countable_ball c).mpr fun V _ => persists isClosed_closure
  filter_upwards [each] with q h a yes W nw S cl sub
  obtain ⟨V,vb,av,vw⟩ := base.mem_nhds_iff.mp nw
  apply mem_of_superset (h V vb (subset_closure ⟨a,av,yes⟩))
  apply closure_minimal _ cl
  rintro p ⟨b,bv,r⟩
  exact sub p b (vw bv) r

def Raise (R : Y → A → Prop) (v : A → ℝ) (q : Y) :=
  ∀ a, R q a → ∀ W ∈ 𝓝 a,
    Retest (fun p b => R p b ∧ v b = v a) q ∨
    ∀ S : Set Y, IsClosed S → S ∉ 𝓝 q →
      (∀ p ∈ S, S ∉ 𝓝 p) →
      ∃ p, p ∉ S ∧ Retest R p ∧ ∃ b ∈ W, R p b ∧ v a < v b

theorem raise [SecondCountableTopology A] (R : Y → A → Prop) {v : A → ℝ} (cv : Continuous v) :
    ∀ᶠ q in residual Y, Raise R v q := by
  let G (p : Y) := Retest R p ∧ Retest (fun z b => R z b ∧ Retest R z) p
  obtain ⟨B,c,_,base⟩ := exists_countable_basis A
  let top (V : Set A) := sSup (v '' {b | b ∈ V ∧ ∃ p, G p ∧ R p b})
  have fixed : ∀ᶠ q in residual Y, ∀ V ∈ B, Retest (fun p b => R p b ∧ v b = top V) q :=
    (eventually_countable_ball c).mpr fun V _ => retest _
  filter_upwards [fixed,show ∀ᶠ q in residual Y, G q from (retest R).and (retest _)] with q h g a yes W nw
  obtain ⟨V,vb,av,vw⟩ := base.mem_nhds_iff.mp nw
  by_cases mx : ∀ b ∈ V, ∀ p, G p → R p b → v b ≤ v a
  · left
    have e : top V = v a := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨a,⟨av,q,g,yes⟩,rfl⟩,?_⟩
      rintro _ ⟨b,⟨m,p,d,r⟩,rfl⟩
      exact mx b m p d r
    rw [← e]
    exact h V vb
  push Not at mx
  obtain ⟨b,m,p,d,r,gt⟩ := mx
  right
  intro S cl _ empty
  by_contra no
  have hit : S ∈ 𝓝 p := by
    apply d.2 b ⟨r,d.1⟩ (V ∩ v ⁻¹' Ioi (v a))
      (inter_mem ((base.isOpen vb).mem_nhds m) (cv.continuousAt (Ioi_mem_nhds gt))) S cl
    exact fun z i u t => by_contra fun bad => no ⟨z,bad,t.2,i,vw u.1,t.1,u.2⟩
  exact empty p (mem_of_mem_nhds hit) hit

end
end Tame.Generic

end
