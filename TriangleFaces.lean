module
public import PureTop
public import LinkCount

@[expose] public section
namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Tower Radial Terminal
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

theorem overlap_point {k : ℕ} (t : Overlap D.star k) (pos : 0 < k) :
    ∃ x : H.B.X, {i | x ∈ D.star i} = (↑t.val : Set D.V) := by
  classical
  obtain ⟨x,hx⟩ := t.property.2
  have n : (0:ℝ) < t.val.card := by rw [t.property.1]; exact_mod_cast pos
  let u (v : D.V) := if v ∈ t.val then (1 / t.val.card : ℝ) else 0
  have mem : u ∈ D.K.points := by
    apply D.K.face _ (D.e.symm x).property
    · intro v
      unfold u
      split <;> positivity
    · simp only [u,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
      exact mul_one_div_cancel n.ne'
    intro v h
    exact if_neg fun hv => ((D.in_star_iff x v).mp (hx v hv)) h
  refine ⟨D.e ⟨u,mem⟩,?_⟩
  ext i
  rw [mem_setOf,D.in_star_iff,D.e.symm_apply_apply,Finset.mem_coe]
  change u i ≠ 0 ↔ _
  by_cases hi : i ∈ t.val
  · rw [show u i = _ from if_pos hi]
    exact iff_of_true (one_div_pos.mpr n).ne' hi
  rw [show u i = 0 from if_neg hi]
  simp [hi]

theorem simplex {k : ℕ} {S : Set D.V} (x : H.B.X)
    (sub : S ⊆ {i | x ∈ D.star i}) (card : S.ncard = k) :
    ∃ s : Overlap D.star k, (↑s.val : Set D.V) = S := by
  rw [Set.ncard_eq_toFinset_card] at card
  exact ⟨⟨(toFinite S).toFinset,card,x,fun _ h => sub ((toFinite S).mem_toFinset.mp h)⟩,
    Finite.coe_toFinset _⟩

theorem extra_count {x : H.B.X} {t : Overlap D.star 3}
    (eq : {i | x ∈ D.star i} = (↑t.val : Set D.V)) :
    (D.extra x).ncard = ({s : Overlap D.star 4 | t.val ⊆ s.val} : Set _).ncard := by
  classical
  have supp (i : D.V) : x ∈ D.star i ↔ i ∈ t.val := Set.ext_iff.mp eq i
  have off {i} (h : i ∈ D.extra x) : i ∉ t.val := fun a => h.1 ((supp i).mpr a)
  let extend (i : D.V) (hi : i ∈ D.extra x) : Overlap D.star 4 := by
    refine ⟨insert i t.val,?_,?_⟩
    · rw [Finset.card_insert_of_notMem (off hi),t.property.1]
    obtain ⟨y,hy,sub⟩ := hi.2
    refine ⟨y,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact hy
    exact sub j ((supp j).mpr m)
  refine Set.ncard_congr extend (fun i _ => Finset.subset_insert _ _) ?_ ?_
  · intro i j hi hj same
    have m : i ∈ (extend i hi).val := Finset.mem_insert_self _ _
    rw [same] at m
    exact (Finset.mem_insert.mp m).resolve_right (off hi)
  intro s hs
  change t.val ⊆ s.val at hs
  obtain ⟨i,hit,e⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨hs,by rw [t.property.1,s.property.1]⟩
  obtain ⟨y,hy⟩ := s.property.2
  have m : i ∈ D.extra x := ⟨fun a => hit ((supp i).mp a),
    y,hy i (by rw [← e]; exact Finset.mem_insert_self _ _),
    fun j hj => hy j (hs ((supp j).mp hj))⟩
  exact ⟨i,m,Subtype.ext e⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
