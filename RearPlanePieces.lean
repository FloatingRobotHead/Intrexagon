module

public import RearKey
public import AuxAmbientSlices

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

theorem rear_sparse_pieces (hw : 0 < w) (hs : w < 1/2)
    (L : Set (Set Space)) (count : L.Countable) (closed : ∀ P ∈ L, IsClosed P) :
    ∃ C : Set (Set (FrameBase τ)), C.Countable ∧
      (∀ S ∈ C, IsCompact S ∧ RearCuttable K hw hs S) ∧
      ∀ x : FrameBase τ, (¬ ∀ j, vertices K w x j ∈ through K (wz K hw hs x)) →
        (∀ S ∈ C, x ∉ S) → ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
          ∃ P ∈ withGrid K L, vertices K w x k ∈ K.activeImage P := by
  have cl := isClosed_eq (Rear.mark_cont (τ := τ) K hw hs) (continuous_const (y := (0:ℝ)))
  obtain ⟨B,cB,inc,cover,_⟩ := cl.isOpen_compl.exists_iUnion_isClosed
  let M := withGrid K L
  let _ : Countable M := (withGrid_countable K count).to_subtype
  let D (p : ℕ × Fin 4 × (Fin 4 → M)) :=
    B p.1 ∩ {x | ∀ k, k ≠ p.2.1 → vertices K w x k ∈ K.activeImage (p.2.2 k).val}
  refine ⟨range D,countable_range D,?_,?_⟩
  · rintro _ ⟨⟨n,j,P⟩,rfl⟩
    let S := D (n,j,P)
    have cs : IsCompact S := by
      apply (cB n).isCompact.inter_right
      rw [ofPred_forall]
      refine isClosed_iInter fun k => ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => (K.activeImage_compact _).isClosed.preimage
        ((continuous_apply k).comp (vertices_continuous K w))
    have thin {T : Set (FrameBase τ)} (sub : T ⊆ S)
        (h : IsTotallyDisconnected ((fun z => clock w z j) '' T)) : IsTotallyDisconnected T := by
      apply disconnected_clocks hs
      intro k
      by_cases e : k = j
      · exact e.symm ▸ h
      exact fixed_clock K (withGrid_closed K closed _ (P k).property) k
        fun _ hx => (sub hx).2 k e
    obtain ⟨q,sur⟩ := exists_surjective_nat ℚ
    refine ⟨cs,fun m => {x ∈ S | clock w x j = (q m : ℝ)},fun m =>
      ⟨cs.inter_right (isClosed_eq (clock_continuous w j) continuous_const),
        thin (fun _ h => h.1) ?_,?_⟩,?_⟩
    · exact fixed_clock K (isClosed_singleton (x := K.curve (q m))) j
        fun _ hx => rational_active K hx.2
    · exact fun x hx on => (inc n hx.1.1 ((Rear.mark_zero K hw hs x).mpr on)).elim
    intro T sub avoid
    apply thin sub
    apply irrational_clock
    rintro x hx r e
    obtain ⟨m,rfl⟩ := sur r
    exact avoid m x hx ⟨sub hx,e⟩
  intro x off avoid j hit
  have mem : x ∈ ⋃ n, B n := by
    rw [cover]
    exact fun e => off ((Rear.mark_zero K hw hs x).mp e)
  obtain ⟨n,hn⟩ := mem_iUnion.mp mem
  let _ : Nonempty M := ⟨⟨_,Or.inr ⟨0,rfl⟩⟩⟩
  have choices (k : Fin 4) (ne : k ≠ j) : ∃ P : M, vertices K w x k ∈ K.activeImage P.val := by
    obtain ⟨P,hP,m⟩ := hit k ne
    exact ⟨⟨P,hP⟩,m⟩
  choose! P hP using choices
  exact avoid _ (mem_range_self (n,j,P)) ⟨hn,hP⟩

end
end Tame.Ray.Box

end
