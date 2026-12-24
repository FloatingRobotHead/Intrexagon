module

public import MarkerIntervals
public import MarkerSplitOrder
public import MarkerZero

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Triangle
open Set Filter Topology

def tipTime (b : Bool) (p : Fin 5 → ℝ) : ℝ := if b then p 0 else p 2

variable {K : Knot} {H : Space →ₗ[ℝ] ℝ} {d : ℝ} {M : Space}
  {p : Fin 5 → ℝ} {b : Bool} {j : Fin 5}

private theorem split_order {m x z : ℝ} (ord : FiveOrder p)
    (hx : x ∈ uIoo (p 0) (p 2)) (hm : m ∈ uIoo (tipTime b p) x)
    (hz : z ∈ uIoo m x) : MarkedOrder b (p 0) m z (p 2) (p 3) (p 4) := by
  apply ord.split b m z
  have chain {a c : ℝ} (ax : x ∈ uIoo a c) (am : m ∈ uIoo a x) :
      (a < m ∧ m < z ∧ z < c) ∨ (c < z ∧ z < m ∧ m < a) := by
    rw [uIoo_eq_union] at ax
    rcases ax with h | h
    · rw [uIoo_of_lt h.1] at am
      rw [uIoo_of_lt am.2] at hz
      exact Or.inl ⟨am.1,hz.1,hz.2.trans h.2⟩
    · rw [uIoo_of_gt h.2] at am
      rw [uIoo_of_gt am.1] at hz
      exact Or.inr ⟨h.1.trans hz.1,hz.2,am.2⟩
  cases b
  · rw [uIoo_comm] at hx
    exact (chain hx hm).symm
  · exact chain hx hm

private theorem tilt_q (pent : StrictAt (K.curve ∘ p) M) (off : H M ≠ d)
    (plane : ∀ i, H (K.curve (p i)) = d) :
    ∀ᶠ z in 𝓝 (p 1), H (K.curve z) = d →
      Nonempty (Marker (K.curve (p 0)) (K.curve z) (K.curve (p 2))
        (K.curve (p 3)) (K.curve (p 4))) := by
  let f := fun z => Function.update (K.curve ∘ p) 1 (K.curve z)
  have co : Continuous f := continuous_const.update 1 K.continuous
  have lim : Tendsto f (𝓝 (p 1)) (𝓝 (K.curve ∘ p)) := by
    convert co.tendsto (p 1) using 2
    exact (Function.update_eq_self 1 (K.curve ∘ p)).symm
  filter_upwards [lim.eventually (pent.open_in_plane off)] with z good eq
  have planar (i) : H (f z i) = d := by
    by_cases hi : i = 1
    · simp [f,hi,eq]
    · simpa [f,hi] using plane i
  simpa [Pentagon,f] using (good planar).1

theorem StrictAt.split_test (pent : StrictAt (K.curve ∘ p) M) (off : H M ≠ d)
    (ord : FiveOrder p) (plane : ∀ i, H (K.curve (p i)) = d)
    (pos : ∃ᶠ y in 𝓝 (p 1), d < H (K.curve y))
    (neg : ∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ H (K.curve x) < d)
    (partner : Partner b (fun y => H (K.curve y)) d (p 0) (p 2) (p 3) (p 4)) :
    Minor.HasCertificate K := by
  obtain ⟨a,c,q,sub⟩ := (tilt_q pent off plane).exists_Ioo_subset
  have close : ∀ᶠ y in 𝓝 (p 1), y ∈ Ioo a c := Ioo_mem_nhds q.1 q.2
  have gap : ∀ᶠ y in 𝓝 (p 1), y ∈ uIoo (p 0) (p 2) := isOpen_Ioo.mem_nhds ord.gap
  obtain ⟨x,⟨qx,nx⟩,cx,gx⟩ := (neg.and_eventually (close.and gap)).exists
  have seg : ∀ᶠ y in 𝓝 (p 1), y ∈ uIoo (tipTime b p) x := isOpen_Ioo.mem_nhds qx
  obtain ⟨m,pm,cm,gm⟩ := (pos.and_eventually (close.and seg)).exists
  obtain ⟨z,hz,eq,nz⟩ := negative_boundary (h := fun u => H (K.curve u))
    (d := d) (m := m) (x := x) (H.continuous_of_finiteDimensional.comp K.continuous) pm nx
  have cz := uIoo_subset_Ioo (Ioo_subset_Icc_self cm) (Ioo_subset_Icc_self cx) hz
  have mkz : Nonempty (Marker (K.curve (p 0)) (K.curve z) (K.curve (p 2))
    (K.curve (p 3)) (K.curve (p 4))) := sub cz eq
  obtain ⟨mk⟩ := mkz
  have sp := frame_of_height (E := K.curve (p 0)) (F := K.curve (p 2)) (G := K.curve (p 3))
    (n := M - K.curve (p 0)) pent.2 (plane 0) (plane 2) (plane 3) pm.ne'
  let v : Fin 5 → ℝ := ![p 0,z,p 2,p 3,p 4]
  have strict : StrictAt (K.curve ∘ v) (K.curve m) := ⟨⟨mk⟩,sp⟩
  refine strict.trefoil (split_order (p := p) (z := z) ord gx gm hz) ?_ pm (Or.inl ⟨nz,partner⟩)
  intro i
  fin_cases i
  · exact plane 0
  · exact eq
  · exact plane 2
  · exact plane 3
  · exact plane 4

private theorem same_side {a q : ℝ} {h : ℝ → Prop}
    (occurs : ∃ᶠ x in 𝓝 q, q ∈ uIoo a x ∧ h x) :
    ∀ᶠ c in 𝓝 a, ∃ᶠ x in 𝓝 q, q ∈ uIoo c x ∧ h x := by
  rcases lt_trichotomy a q with lt|eq|gt
  · filter_upwards [gt_mem_nhds lt] with c hc
    refine occurs.mono fun x hx => ⟨mem_uIoo_of_lt hc ?_,hx.2⟩
    have hq := hx.1
    rw [uIoo_eq_union] at hq
    exact hq.elim (fun h => h.2) (fun h => (lt.asymm h.2).elim)
  · obtain ⟨x,hx,_⟩ := occurs.exists
    subst a
    exact (left_notMem_uIoo hx).elim
  · filter_upwards [lt_mem_nhds gt] with c hc
    refine occurs.mono fun x hx => ⟨mem_uIoo_of_gt ?_ hc,hx.2⟩
    have hq := hx.1
    rw [uIoo_eq_union] at hq
    exact hq.elim (fun h => (gt.asymm h.1).elim) (fun h => h.1)

theorem Approximable.split_test (ap : Approximable K H d M p 1 j) (ord : FiveOrder p)
    (pos : ∃ᶠ y in 𝓝 (p 1), d < H (K.curve y))
    (neg : ∃ᶠ x in 𝓝 (p 1), p 1 ∈ uIoo (tipTime b p) x ∧ H (K.curve x) < d)
    (partner : ∀ v : Fin 5 → ℝ, v j = p j →
      Partner b (fun y => H (K.curve y)) d (v 0) (v 2) (v 3) (v 4)) :
    Minor.HasCertificate K := by
  obtain ⟨y,hy⟩ := pos.exists
  have co : Continuous (tipTime b) := by unfold tipTime; cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have good := ord.stable.and ((co.tendsto p).eventually (same_side neg))
  obtain ⟨v,⟨order,far⟩,vq,vj,plane,pent⟩ := ap.change hy.ne' _ good
  refine pent.split_test hy.ne' order plane ?_ ?_ (partner v vj)
  · rw [vq]; exact pos
  · rw [vq]; exact far

end Tame.Triangle

end
