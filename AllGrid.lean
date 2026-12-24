module

public import GridChoice
public import AllCuts

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Split Lift Model
noncomputable section

set_option maxHeartbeats 1400000 in
theorem choose_all_grid_weights (K : Knot) {τ : ℝ} (ht : 0 < τ) (W : ℕ → ℝ)
    (hw : ∀ a, 0 < W a) (hs : ∀ a, W a < 1/2)
    (bad : ¬ OpenPairs K) (T : ℕ → Bool → ℝ) (pos : ∀ n i, 0 < T n i)
    (L : Set (Set Space)) (cl : L.Countable) :
    ∃ C : ℕ → Bool → FrameBase τ → ℝ, (∀ a i, Continuous (C a i)) ∧
      (∀ a i d u, C a i (topEdge d,u) = C a i (bottom d,u)) ∧
      (∀ a i x, C a i x ∈ Icc (3/4 : ℝ) (5/4)) ∧
      (∀ a x, (∀ i, growth K (hw a) (hs a) x i * C a i x = T a i) →
        Selected K (hw a) (hs a) x) ∧
      (∀ a, GridControl K (hw a) (hs a) T (C a)) ∧
      (∀ a b (x y : FrameBase τ), x.1 = y.1 →
        (∀ i, gap (W a) x i = gap (W b) y i) → ∀ i, C a i x = C b i y) ∧
      ∀ n i, Rear.StraddlingOn K τ L (Rear.PhysicalSlice K hw hs (fun b => C b i) i (T n i)) := by
  choose S cs small sel using fun a => selection_pieces (τ := τ) K (hw a) (hs a) bad
  let : ∀ a, Countable (S a) := fun a => (cs a).to_subtype
  choose F smallF thin using fun a (A : S a) => (small a A.val A.property).2
  let R (a : ℕ) (p : S a × ℕ) := F a p.1 p.2
  obtain ⟨f,cf,sf,bf,off,fcompat,fsafe⟩ := Rear.miss_all K true ht W hw hs
    (L := fun n => T n true) (fun n => pos n true) R (fun a p => smallF a p.1 p.2) L cl
  let E (a : ℕ) (p : S a) := p.val ∩
    {x | growth K (hw a) (hs a) x true * f a x = T a true}
  have smallE (a p) : IsCompact (E a p) ∧ IsTotallyDisconnected (E a p) ∧
      ∀ x ∈ E a p, GoodRear K (hw a) (hs a) x := by
    refine ⟨(small a _ p.property).1.inter_right
      (isClosed_eq ((growth_continuous K (hw a) (hs a) true).mul (cf a)) continuous_const),
      thin a p (E a p) inter_subset_left ?_,fun x h on => ((fsafe a).hit h.2 on).good⟩
    exact fun m x h => off a a x h.2 (p,m)
  obtain ⟨g,cg,sg,bg,avoid,gcompat,gsafe⟩ := Rear.miss_all K false ht W hw hs
    (L := fun n => T n false) (fun n => pos n false) E smallE L cl
  let C (a : ℕ) (i : Bool) := if i then f a else g a
  have all (n i) : Rear.StraddlingOn K τ L
      (Rear.PhysicalSlice K hw hs (fun b => C b i) i (T n i)) := by
    cases i
    · exact gsafe n
    exact fsafe n
  refine ⟨C,?_,?_,?_,?_,?_,?_,all⟩
  · intro a i; cases i; exact cg a; exact cf a
  · intro a i; cases i; exact sg a; exact sf a
  · intro a i; cases i; exact bg a; exact bf a
  · intro a x eq
    apply sel a x (fun line => ((fsafe a).hit (eq true) line).good)
    intro A ha h
    exact avoid a a x (eq false) ⟨A,ha⟩ ⟨h,eq true⟩
  case refine_6 =>
    intro a b x y base gaps i
    cases i
    · exact gcompat a b x y base gaps
    exact fcompat a b x y base gaps
  intro a
  intro n i x eq
  have g : GoodRear K (hw a) (hs a) x := fun on => ((all n i).hit (a := a) eq on).good
  refine ⟨g,?_⟩
  intro comp
  intro P hp j k ne hj hk
  have h := ((all n i).hit (a := a) eq comp.on_line).crosses P hp j k
  rw [Rear.physical_vertices] at h
  rcases h (comp.distinct.ne ne) (K.activeImage_subset (listed_closed hp) hj)
      (K.activeImage_subset (listed_closed hp) hk) with left|right
  · have out := left.inactive
    rw [clock_vertices,Rear.physical_vertices] at out
    exact out hj
  have out := right.inactive
  rw [clock_vertices,Rear.physical_vertices] at out
  exact out hk

end
end Tame.Ray.Box

end
