module

public import Intrexagon.RootChoice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Clear
open Set Filter Topology Metric Flow Turn Stack Engulf
noncomputable section

def PairFixed (A B : Set Z) (G H : Z ≃ₜ Z) :=
  ∀ x ∈ A, ∀ y ∈ B, G x = H y → Engulf.Germ G x ∧ Engulf.Germ H y

structure Run {ι : Type} (O : Set Z) (u : Z) (E : ι → Set Z) (Y J : Set ι)
    (R : ι → ι → Prop) (U : Set Z) (G : ι → Z ≃ₜ Z) : Prop where
  step : ∀ i, Move O (E i) (G i '' E i) (closure U) (G i)
  off : ∀ i ∉ J, G i = Homeomorph.refl Z
  clear : ∀ i ∈ Y ∩ J, u ∉ G i '' E i
  keeps : ∀ i ∈ J, ∀ j ∈ J, R i j → PairFixed (E i) (E j) (G i) (G j)

variable {ι : Type} {D U V T B : Set Z} {u : Z} {J Y : Set ι}
  {R : ι → ι → Prop} {E : ι → Set Z} {W : ι → Set (Set Z)} {i j : ι}
variable {O A C L : Set Z} {G H : Z ≃ₜ Z}

theorem PairFixed.symm (p : PairFixed A B G H) : PairFixed B A H G :=
  fun _ h _ k e => (p _ k _ h e.symm).symm

theorem Move.weaken (g : Move O A B L G) (h : O ⊆ C) : Move C A B L G :=
  ⟨g.approx,g.lift.mono h,fun _ n => g.off _ (fun y => n (h y)),g.image,g.fix⟩

theorem Move.germ_image (g : Move O A B L G) {x} (n : G x ∉ O) : Engulf.Germ G x :=
  g.off x (fun m => n (by rw [G.injective (g.off _ n).here]; exact m))

theorem Root.pair (a : Layout D R E W) (_m : i ∈ J) (n : j ∈ J) (r : R i j)
    (g : Move O (E i) (G '' E i) (closure U ∪ closure (⋃₀ nearSides W U Y J i)) G)
    (h : Move (O \ G '' E i) (E j) (H '' E j) (closure U) H) :
    PairFixed (E i) (E j) G H := by
  intro x p y q e
  have z : Engulf.Germ H y :=
    h.germ_image (fun b => b.2 (e ▸ mem_image_of_mem _ p))
  have l : G x = y := e.trans z.here
  obtain ⟨V,w,vj,dual⟩ := a.facing i j r
  have e0 : opposite (opposite V) = V := by unfold opposite at *; rw [dual,compl_compl]
  have v : V ∈ nearSides W U Y J i := Or.inl ⟨w,e0,j,n,vj⟩
  have cv : y ∈ closure V := not_not.mp (disjoint_left.mp (a.avoids j _ vj) q)
  exact ⟨g.fix _ p (Or.inr (l.symm ▸ closure_mono (subset_sUnion_of_mem v) cv)),z⟩

theorem Run.empty (O : Set Z) (u : Z) (E : ι → Set Z)
    (R : ι → ι → Prop) (U : Set Z) (h : ¬ (Y ∩ J).Nonempty) :
    Run O u E Y J R U (fun _ => Homeomorph.refl Z) := by
  refine ⟨?_,fun _ _ => rfl,fun i m => (h ⟨i,m⟩).elim,?_⟩
  · intro i
    rw [show (Homeomorph.refl Z) '' E i = E i from Set.image_id _]
    exact Move.refl _ _ _
  exact fun _ _ _ _ _ _ _ _ _ _ =>
    ⟨Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

open Classical in
theorem Run.insert (a : Layout D R E W) (sym : ∀ ⦃i j⦄, R i j → R j i)
    (ir : ∀ i, ¬ R i i) (m : i ∈ J)
    (g : Move O (E i) (G '' E i) (closure U ∪ closure (⋃₀ nearSides W U Y J i)) G)
    (removed : u ∉ G '' E i) {N : ι → Z ≃ₜ Z}
    (h : Run (O \ G '' E i) u E Y (J \ {i}) R U N) :
    Run O u E Y J R U (Function.update N i G) := by
  constructor
  · intro j
    by_cases z : j = i
    · subst j
      rw [Function.update_self]
      exact g.restrict subset_union_left
    rw [Function.update_of_ne z]
    exact (h.step j).weaken sdiff_subset
  · intro j n
    rw [Function.update_of_ne (show j ≠ i from fun e => n (e.symm ▸ m))]
    exact h.off _ (fun v => n v.1)
  · intro j n
    by_cases z : j = i
    · subst j
      rw [Function.update_self]
      exact removed
    rw [Function.update_of_ne z]
    exact h.clear _ ⟨n.1,n.2,z⟩
  intro j y k z r
  by_cases l : j = i
  · subst j
    have n : k ≠ i := fun e => ir i (e ▸ r)
    rw [Function.update_self,Function.update_of_ne n]
    exact Root.pair a m z r g (h.step k)
  rw [Function.update_of_ne l]
  by_cases n : k = i
  · subst k
    rw [Function.update_self]
    exact (Root.pair a m y (sym r) g (h.step j)).symm
  rw [Function.update_of_ne n]
  exact h.keeps _ ⟨y,l⟩ _ ⟨z,n⟩ r

theorem Root.pinned (g : Root D u E Y U T) (a : Layout D R E W)
    (f : Field D E) (t : sparse D T R E) (q : Graph.Thin T) (m : u ∈ D)
    (hit : ∀ i, u ∈ E i) (sym : ∀ ⦃i j⦄, R i j → R j i) (ir : ∀ i, ¬ R i i)
    (fin : J.Finite) (o : O ∈ 𝓝 u) : ∃ N, Run O u E Y J R U N ∧
      ∀ i, Overlap U (E i) u → N i = Homeomorph.refl Z := by
  classical
  induction J using (measure (fun S : Set ι => S.ncard)).wf.induction generalizing O with
  | h J ih =>
    by_cases w : (Y ∩ J).Nonempty
    · obtain ⟨i,z,no,G,b,r⟩ := g.unblocked_step a f t q m hit fin w O o
      have cp := (f.comp i).image G.continuous
      have d : J \ {i} ⊂ J := ⟨sdiff_subset,fun p => (p z).2 rfl⟩
      obtain ⟨N,y,pin⟩ := ih _ (ncard_lt_ncard d fin) fin.sdiff
        (inter_mem o (cp.isClosed.isOpen_compl.mem_nhds r))
      refine ⟨_,y.insert a sym ir z b r,?_⟩
      intro j k
      have ne : j ≠ i := fun eq => no (eq ▸ k)
      rw [Function.update_of_ne ne]
      exact pin j k
    exact ⟨_,Run.empty O u E R U w,fun _ _ => rfl⟩

end
end Tame.Clear

end
