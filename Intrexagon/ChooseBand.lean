module

public import Intrexagon.OpenSides

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

def opposite (V : Set Z) := (closure V)ᶜ

def sector (u : Z) (V : Set Z) : Filter.Germ (𝓝 u) Prop := ↑(fun x => x ∈ V)

variable {ι : Type*} {U V W E T : Set Z} {u : Z} {s t : Set (Set Z)} {S : ι → Set (Set Z)}

theorem sector_le : sector u U ≤ sector u V ↔ ∀ᶠ x in 𝓝 u, x ∈ U → x ∈ V := by
  unfold sector
  rw [Filter.Germ.coe_le]
  rfl

theorem opposite_of_separate (o : IsOpen U) (n : ¬ Overlap U V u) :
    sector u U ≤ sector u (opposite V) := by
  apply sector_le.mpr
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show u ∉ closure (U ∩ V) from n)]
    with x h using fun m a => h (o.inter_closure ⟨m,a⟩)

theorem sector_strict (o : IsOpen U) (n : ¬ Overlap U V u)
    (e : ∃ᶠ x in 𝓝 u, x ∉ U ∧ x ∈ opposite V) : sector u U < sector u (opposite V) := by
  refine lt_of_le_not_ge (opposite_of_separate o n) fun k => ?_
  obtain ⟨x,⟨m,r⟩,h⟩ := (e.and_eventually (sector_le.mp k)).exists
  exact m (h r)

theorem choose_band (p : s.Finite) (n : s.Nonempty)
    (a : ∀ U ∈ s, ∃ i, U ∈ S i ∧ (S i).Finite ∧ (∀ V ∈ S i, Side V u) ∧
      ∀ V ∈ S i, ¬ Overlap U V u →
        opposite V ∈ s ∧ sector u U < sector u (opposite V)) :
    ∃ i, ∃ U ∈ s, U ∈ S i ∧ Side (⋃₀ S i) u := by
  obtain ⟨U,m,h⟩ := p.exists_maximalFor (sector u) _ n
  obtain ⟨i,q,f,b,t⟩ := a U m
  refine ⟨i,U,m,q,Side.star f b q ?_⟩
  intro V v
  by_contra y
  obtain ⟨r,z⟩ := t V v y
  exact z.not_ge (h r z.le)

theorem choose_free (p : s.Finite) (n : s.Nonempty)
    (a : ∀ U ∈ s, ∃ i, U ∈ S i)
    (b : ∀ i, (S i).Finite)
    (c : ∀ i, ∀ V ∈ S i, Side V u ∧ opposite V ∈ s)
    (d : ∀ i, (S i).Nonempty → ∃ᶠ x in 𝓝 u, x ∈ opposite (⋃₀ S i)) :
    ∃ i, ∃ U ∈ s, U ∈ S i ∧ Side (⋃₀ S i) u := by
  apply choose_band p n
  intro U m
  obtain ⟨i,h⟩ := a U m
  refine ⟨i,h,b i,fun V v => (c i V v).1,?_⟩
  intro V v l
  refine ⟨(c i V v).2,sector_strict (c i U h).1.op l ?_⟩
  exact (d i ⟨_,h⟩).mono fun _ e => ⟨fun q => e (subset_closure (subset_sUnion_of_mem h q)),
    fun q => e (closure_mono (subset_sUnion_of_mem v) q)⟩

theorem escapes (q : Graph.Thin T) (m : u ∈ E) (mu : u ∈ W)
    (o : IsOpen W) (c : IsConnected (E ∪ Wᶜ)) (other : (Wᶜ).Nonempty)
    (sub : (E ∩ closure U) ∩ W ⊆ T) : ∃ᶠ x in 𝓝 u, x ∈ opposite U := by
  by_contra n
  have e : ∀ᶠ x in 𝓝 u, x ∈ closure U := by simpa [opposite] using (not_frequently.mp n)
  obtain ⟨O,p,a,b⟩ := _root_.mem_nhds_iff.mp (inter_mem (o.mem_nhds mu) e)
  have s : E ∪ Wᶜ ⊆ Oᶜ ∪ T := by
    intro x mx
    by_cases z : x ∈ O
    · exact Or.inr (sub ⟨⟨mx.resolve_right (fun w => w (p z).1),(p z).2⟩,(p z).1⟩)
    exact Or.inl z
  obtain ⟨v,d⟩ := other
  have i := q.isolated a.isClosed_compl c.isPreconnected s (Or.inl m) (fun x => x b)
  exact d ((i (Or.inl m) (Or.inr d)) ▸ mu)

end
end Tame.Engulf

end
