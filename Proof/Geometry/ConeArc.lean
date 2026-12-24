module

public import JointData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
noncomputable section

variable {K : Knot} {T : ℕ → PairLevel} {R : ℕ → ConeTest K} (series : Series T R)

include series in
theorem Series.growth_small {a : ℝ} (ha : 0 < a) (n : ℕ) (z : (R n).S) (i : Bool)
    (low : T n i < a/2) : growth K (R n).hw (R n).hs z.val.1 i < a := by
  have e := z.property.1 i
  rw [series.levels n] at e
  by_contra! ge
  apply low.not_ge
  rw [div_eq_mul_one_div,← e]
  exact mul_le_mul ge ((by norm_num : (1:ℝ)/2 ≤ 3/4).trans
    ((series.marked n).bc _ _).1) (by norm_num) (ha.le.trans ge)

include series in
theorem Series.sections (tiny : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, T n i < ε)
    {P : Set Space} (hp : P ∈ Support.planes K)
    {B : Set FourPoints} (sub : B ⊆ InSection K P) (conn : IsConnected B)
    (hits : ∀ n, (B ∩ (R n).B).Nonempty) :
    ∃ I J : Set Space, SectionInterval K P I ∧ SectionInterval K P J ∧
      ∀ v ∈ B, v 0 ∈ I ∧ v 1 ∈ I ∧ v 2 ∈ J ∧ v 3 ∈ J := by
  obtain ⟨_,h₀,_,⟨z₀,_,rfl⟩,rfl⟩ := hits 0
  let p := vertices K (R 0).w z₀.1
  let A := range K.curve ∩ P
  let D (j : Fin 4) := connectedComponentIn A (p j)
  have fixed (j : Fin 4) (v : FourPoints) (hv : v ∈ B) : v j ∈ D j := by
    have pc := conn.2.image _ (continuous_apply j).continuousOn
    exact pc.subset_connectedComponentIn (mem_image_of_mem _ h₀)
      (by rintro _ ⟨x,hx,rfl⟩; exact sub hx j) (mem_image_of_mem _ hv)
  have pair (i : Bool) (j k : Fin 4)
      (left : ∀ n (x : FrameBase (R n).τ), vertices K (R n).w x j = K.curve (start x i))
      (right : ∀ n (x : FrameBase (R n).τ), vertices K (R n).w x k =
        K.curve (start x i + gap (R n).w x i)) :
      SectionInterval K P (D j) ∧ D j = D k := by
    have eq : D j = D k := by
      by_contra ne
      obtain ⟨a,ha,low⟩ := short_arcs hp (sub h₀ j) (sub h₀ k)
      obtain ⟨n,hn⟩ := tiny (a/2) (half_pos ha)
      obtain ⟨_,hx,_,⟨z,hz,rfl⟩,rfl⟩ := hits n
      have mem : K.curve (start z.1 i + gap (R n).w z.1 i) ∈ D k := (right n z.1) ▸ fixed k _ hx
      have arc := low _ _ (start_mem (R n).ht z.1 i) _ (gap_unit (R n).hw (R n).hs z.1 i)
        ((left n z.1) ▸ fixed j _ hx) mem (series.growth_small ha n ⟨z,hz⟩ i (hn i))
      have end' := arc _ (right_mem_Icc.mpr
        (le_add_of_nonneg_right (gap_unit (R n).hw (R n).hs z.1 i).1))
      exact ne ((connectedComponentIn_eq end').trans (connectedComponentIn_eq mem).symm)
    refine ⟨?_,eq⟩
    have e : p j = K.curve (start z₀.1 i) := left 0 _
    have mem : K.curve (start z₀.1 i) ∈ P := e ▸ (sub h₀ j).2
    have same : D j = connectedComponentIn A (K.curve (start z₀.1 i)) := by rw [← e]
    refine ⟨_,mem,same.trans (K.section_lift (listed_closed hp) mem),same,?_⟩
    intro one
    have h : p j = p k := one (fixed j _ h₀) (eq.symm ▸ fixed k _ h₀)
    have g := gap_mem (R 0).hs z₀.1 i
    exact knot_distinct K (lt_add_of_pos_right _ ((R 0).hw.trans_le g.1))
      (add_lt_add_right (g.2.trans_lt (sub_lt_self _ (R 0).hw)) _)
      (e.symm.trans (h.trans (right 0 _)))
  obtain ⟨si,u⟩ := pair false 0 1 (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨sj,v⟩ := pair true 2 3 (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨_,_,si,sj,fun _ h =>
    ⟨fixed 0 _ h,u.symm ▸ fixed 1 _ h,fixed 2 _ h,v.symm ▸ fixed 3 _ h⟩⟩

include series in
theorem Series.arcs {P I J : Set Space} (hp : P ∈ Support.planes K)
    (si : SectionInterval K P I) (sj : SectionInterval K P J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n, (∀ i, T n i < ε) → ∀ z : (R n).S,
      let v := ((R n).base z).val
      v 0 ∈ I ∧ v 1 ∈ I ∧ v 2 ∈ J ∧ v 3 ∈ J → WithinIntervals K (R n).w z.val.1 I J := by
  have bound (i : Bool) : ∃ a : ℝ, 0 < a ∧ ∀ n, T n i < a → ∀ z : (R n).S,
      let x := z.val.1
      let S := if i then J else I
      K.curve (start x i) ∈ S → K.curve (start x i + gap (R n).w x i) ∈ S →
      ∀ t ∈ Icc (start x i) (start x i + gap (R n).w x i), K.curve t ∈ S := by
    have s : SectionInterval K P (if i then J else I) := by split <;> assumption
    obtain ⟨t,ht,_,e,_⟩ := s
    obtain ⟨a,ha,h⟩ := short_arcs hp (show K.curve t ∈ range K.curve ∩ P from
      ⟨mem_range_self _,ht⟩) (v := K.curve t) ⟨mem_range_self _,ht⟩
    rw [← e] at h
    exact ⟨a/2,half_pos ha,fun n low z l r => h _ _ (start_mem (R n).ht _ i)
      _ (gap_unit (R n).hw (R n).hs _ i) l r (series.growth_small ha n z i low)⟩
  obtain ⟨a,ha,u⟩ := bound false
  obtain ⟨b,hb,v⟩ := bound true
  refine ⟨min a b,lt_min ha hb,?_⟩
  rintro n low z _ ⟨l,r,p,q⟩ i
  cases i
  · exact u n ((low false).trans_le (min_le_left _ _)) z l r
  exact v n ((low true).trans_le (min_le_right _ _)) z p q

end
end Tame.Ray.Box

end
