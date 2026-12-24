module

public import Intrexagon.LastHinge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode}
  {g : ℝ → Strip} {D : Set ℝ} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T S : Set ℝ}
variable {U : Set ℝ}

theorem component_labels {U : Bool → Set ℝ} (o : ∀ s, IsOpen (U s))
    (a : IsOpen D) (sub : S ⊆ D)
    (choose : ∀ T ⊆ S, IsPreconnected T → ∃ s, T ⊆ U s) :
    ∃ d : ℝ → Option Bool, (∀ x ∉ D, d x = none) ∧
      ∀ i ∈ S, ∃ s, i ∈ U s ∧ ∀ᶠ x in 𝓝 i, d x = some s := by
  classical
  have c (x) (_ : x ∈ S) :
      MapsTo id (connectedComponentIn S x) (U true) ∨
      MapsTo id (connectedComponentIn S x) (U false) := by
    obtain ⟨s,h⟩ := choose _ (connectedComponentIn_subset S x) isPreconnected_connectedComponentIn
    cases s
    · exact .inr h
    exact .inl h
  have e : IsEmbedding (S.domRestrict id) := IsEmbedding.subtypeVal
  obtain ⟨A,B,ca,cb,_,w⟩ := two_stops e isClosed_empty (fun _ _ => notMem_empty _) (o _) (o _) c
  have lip (T : Set ℝ) : Continuous (buffer T) :=
    (show LipschitzWith 1 (buffer T) from LipschitzWith.of_dist_le_mul
      fun a b => by simpa [Real.dist_eq] using buffer_lip T a b).continuous
  let d (x : ℝ) : Option Bool := if x ∈ D then
    if buffer B x < buffer A x then some true else some false else none
  refine ⟨d,fun _ n => ite_eq_right n,?_⟩
  intro i mi
  have y := a.mem_nhds (sub mi)
  rcases w _ mi with ⟨u,v,g⟩|⟨u,v,g⟩
  · have h : buffer B i < buffer A i :=
      (buffer_eq g).trans_lt (buffer_pos (by rwa [show closure A = A from ca.closure_eq]))
    refine ⟨true,u,?_⟩
    filter_upwards [y,((lip B).tendsto i).eventually_lt
      ((lip A).tendsto i) h] with x r b
    simp [d,r,b]
  have h : buffer A i < buffer B i :=
    (buffer_eq v).trans_lt (buffer_pos (by rwa [show closure B = B from cb.closure_eq]))
  refine ⟨false,u,?_⟩
  filter_upwards [y,((lip A).tendsto i).eventually_lt
    ((lip B).tendsto i) h] with x r b
  simp [d,r,b.not_gt]

def trouble (J : Camera) (K : Knot) (p k L l r : ℝ) (s : Bool) : Set Flow.Times :=
  {w ∈ Icc l r ×ˢ Icc L l | Bond J K p w.2 w.1 ∧ Access J K p k s w.2 w.1}

def cleanLeft (J : Camera) (K : Knot) (p k L l r : ℝ) (s : Bool) :=
  (Prod.fst '' closure (trouble J K p k L l r s))ᶜ

theorem cleanLeft_open (J K p k L l r s) : IsOpen (cleanLeft J K p k L l r s) := by
  have h : closure (trouble J K p k L l r s) ⊆ Icc l r ×ˢ Icc L l :=
    closure_minimal (fun _ a => a.1) (isClosed_Icc.prod isClosed_Icc)
  exact (((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure h).image
    continuous_fst).isClosed.isOpen_compl

theorem NearShort.clean (q : NearShort J K p m L a l t r R) (mi : i ∈ Ioo l r) :
    i ∈ cleanLeft J K p k L l r s ↔
      ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i := by
  constructor
  · intro u j mj b d
    exact u ⟨(i,j),subset_closure ⟨⟨Ioo_subset_Icc_self mi,mj⟩,b,d⟩,rfl⟩
  rintro h ⟨⟨i',j⟩,y,e⟩
  change i' = i at e
  subst i'
  have mj := (closure_minimal (show trouble J K p k L l r s ⊆ Icc l r ×ˢ Icc L l
    from fun _ h => h.1) (isClosed_Icc.prod isClosed_Icc) y).2
  have w := mem_closure_iff_frequently.mp y
  exact h _ mj (q.tgt.bond_closed q.arc.v mj.1 (mj.2.trans_lt mi.1)
    (mi.2.trans q.frame.right).le (w.mono fun _ z => z.2.1)) (far_closed (w.mono fun _ z => z.2.2))

end
end Tame.Level

end
