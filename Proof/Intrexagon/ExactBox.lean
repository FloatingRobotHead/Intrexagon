module

public import Intrexagon.MarkedMaps
public import Intrexagon.ChartCriterion
public import Intrexagon.Outer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Metric Topology Filter Function Turn PL
noncomputable section
variable {K : Knot} {a b t : ℝ} {G : Space ≃ₜ Strip} {D W : Set Space}

structure Shell (K : Knot) (G : Space ≃ₜ Strip) (a b : ℝ) : Prop where
  lt : a < b
  short : b < a+1
  sides : ∀ u ∈ Ico a (a+1),
    (‖G (K.curve u)‖ < 1 ↔ a < u ∧ u < b) ∧ (‖G (K.curve u)‖ ≤ 1 ↔ u ≤ b)

def cube (G : Space ≃ₜ Strip) : Set Space := {x | ‖G x‖ ≤ 1}

def marks (K : Knot) (a b : ℝ) : Set Space := {K.curve a,K.curve b}

theorem Shell.rim (s : Shell K G a b) {x : Space} (m : x ∈ range K.curve) :
    ‖G x‖ = 1 ↔ x ∈ marks K a b := by
  constructor
  · rintro e
    obtain ⟨t,rfl⟩ := m
    obtain ⟨u,d,f⟩ := represent K a t
    rw [← f] at e ⊢
    obtain ⟨l,r⟩ := s.sides u d
    rcases d.1.eq_or_lt with eq|lt
    · rw [eq]; exact Or.inl rfl
    rcases (r.mp e.le).eq_or_lt with eq|lt'
    · rw [eq]; exact Or.inr rfl
    exact (e.not_lt (l.mpr ⟨lt,lt'⟩)).elim
  rintro (rfl|h)
  · obtain ⟨l,r⟩ := s.sides a ⟨le_rfl,by linarith⟩
    exact le_antisymm (r.mpr s.lt.le) (le_of_not_gt fun q => (lt_irrefl a) (l.mp q).1)
  rw [show x = K.curve b from h]
  obtain ⟨l,r⟩ := s.sides b ⟨s.lt.le,s.short⟩
  exact le_antisymm (r.mpr le_rfl) (le_of_not_gt fun q => (lt_irrefl b) (l.mp q).2)

theorem cube_control (op : IsOpen W) (sub : cube G ⊆ W) :
    ∀ᶠ P in 𝓝 G, cube P ⊆ W := by
  have a : MapsTo G.symm (closedBall 0 1) W := by
    intro x h
    apply sub
    change ‖G (G.symm x)‖ ≤ 1
    simpa only [Homeomorph.apply_symm_apply,mem_closedBall,dist_zero_right] using h
  filter_upwards [hmaps (hsymm (show Tendsto id (𝓝 G) (𝓝 G) from tendsto_id))
    (isCompact_closedBall _ _) op a] with P t x m
  have b : P x ∈ closedBall 0 1 := by rwa [mem_closedBall,dist_zero_right]
  simpa only [id_eq,Homeomorph.symm_apply_apply] using t b

theorem Shell.adjust (s : Shell K G a b) (g : Made G)
    (od : IsOpen D) (md : marks K a b ⊆ D)
    {Q : Set (Space ≃ₜ Strip)} (q : Q ∈ 𝓝 G) :
    ∃ (P : Space ≃ₜ Strip) (E : Space ≃ₜ Space), Both P ∧ Made E ∧ P ∈ Q ∧
      EqOn E id Dᶜ ∧ Shell K (E.trans P) a b := by
  let O : Set (Space × Strip) := {p | (‖G p.1‖ < 1 ∧ ‖p.2‖ < 1) ∨ (1 < ‖G p.1‖ ∧ 1 < ‖p.2‖)}
  have c := (G.continuous.comp (continuous_fst (Y := Strip))).norm
  have d := (continuous_snd (X := Space) (Y := Strip)).norm
  have t : Continuous (fun _ : Space × Strip => (1 : ℝ)) := continuous_const
  have o : IsOpen O := ((isOpen_lt c t).inter
    (isOpen_lt d t)).union
      ((isOpen_lt t c).inter (isOpen_lt t d))
  have graph : CheckGraph G (range K.curve) (marks K a b) O := by
    intro x m n
    exact (lt_or_gt_of_ne (mt (s.rim m).mp n)).imp (fun l => ⟨l,l⟩) fun l => ⟨l,l⟩
  obtain ⟨P,E,i,j,k,z,sg,ns⟩ := g.marked _ ((finite_singleton _).insert _) ⟨_,Or.inl rfl⟩ D od md
    _ (Ray.knot_compact K) _ o graph _ q
  refine ⟨P,E,i,j,k,z,s.lt,s.short,?_⟩
  intro u h
  obtain ⟨v,w⟩ := s.sides u h
  by_cases t : K.curve u ∈ marks K a b
  · rw [ns t]
    exact ⟨v,w⟩
  rcases sg _ (mem_range_self u) t with ⟨p,f⟩|⟨p,f⟩
  · exact ⟨iff_of_true f (v.mp p),iff_of_true f.le (w.mp p.le)⟩
  exact ⟨iff_of_false (not_lt.mpr f.le) (mt v.mpr (not_lt.mpr p.le)),
    iff_of_false f.not_ge (mt w.mpr p.not_ge)⟩

end
end Tame.View

end
