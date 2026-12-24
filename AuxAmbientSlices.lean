module

public import PlanePieces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology
noncomputable section
variable (K : Knot) {τ w : ℝ}

def withGrid (L : Set (Set Space)) : Set (Set Space) :=
  L ∪ range (fun r : ℚ => {K.curve r})

theorem withGrid_countable {L : Set (Set Space)} (c : L.Countable) :
    (withGrid K L).Countable := c.union (countable_range _)

theorem withGrid_closed {L : Set (Set Space)} (c : ∀ P ∈ L, IsClosed P) :
    ∀ P ∈ withGrid K L, IsClosed P := by
  rintro P (h|⟨r,rfl⟩)
  · exact c P h
  · exact isClosed_singleton

theorem point_active (t : ℝ) : K.curve t ∈ K.activeImage {K.curve t} := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq isClosed_singleton]
  refine ⟨rfl,?_⟩
  intro h
  obtain ⟨s,ts,st,e⟩ := (eventually_mem_nhdsWithin.and
    ((gt_mem_nhds (lt_add_one t) |>.and (mem_interior_iff_mem_nhds.mp h)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t)))).exists
  exact knot_distinct K ts st (show K.curve s = K.curve t from e).symm

def SparseClocks (w : ℝ) (L : Set (Set Space)) (T : Set (FrameBase τ)) : Prop :=
  ∀ x ∈ T, ∀ j : Fin 4, ¬ ∀ k, k ≠ j →
    ∃ P ∈ withGrid K L, vertices K w x k ∈ K.activeImage P

theorem SparseClocks.third {L : Set (Set Space)} {T : Set (FrameBase τ)}
    (h : SparseClocks K w L T) {x} (hx : x ∈ T)
    {i j k : Fin 4} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {P Q R} (p : P ∈ withGrid K L) (q : Q ∈ withGrid K L) (r : R ∈ withGrid K L)
    (hi : vertices K w x i ∈ K.activeImage P) (hj : vertices K w x j ∈ K.activeImage Q)
    (hk : vertices K w x k ∈ K.activeImage R) : False := by
  have all : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∃ d : Fin 4, ∀ u, u ≠ d → u = a ∨ u = b ∨ u = c := by decide
  obtain ⟨d,hd⟩ := all i j k ij ik jk
  apply h x hx d
  intro u hu
  rcases hd u hu with rfl|rfl|rfl
  · exact ⟨P,p,hi⟩
  · exact ⟨Q,q,hj⟩
  · exact ⟨R,r,hk⟩

theorem rational_active {x : FrameBase τ} {i} {r : ℚ} (e : clock w x i = (r : ℝ)) :
    vertices K w x i ∈ K.activeImage {K.curve r} := by
  rw [← clock_vertices,e]
  exact point_active K _

theorem sparse_two {L : Set (Set Space)} {T : Set (FrameBase τ)}
    (hs : w < 1/2) (h : SparseClocks K w L T)
    (c : ∀ P ∈ L, IsClosed P) {i j : Fin 4} (ij : i ≠ j)
    {P Q} (p : P ∈ withGrid K L) (q : Q ∈ withGrid K L) :
    IsTotallyDisconnected {x ∈ T | vertices K w x i ∈ K.activeImage P ∧
      vertices K w x j ∈ K.activeImage Q} := by
  apply disconnected_clocks hs
  intro k
  by_cases ki : k = i
  · subst k
    exact fixed_clock K (withGrid_closed K c P p) i fun _ hz => hz.2.1
  by_cases kj : k = j
  · subst k
    exact fixed_clock K (withGrid_closed K c Q q) j fun _ hz => hz.2.2
  apply irrational_clock
  rintro x ⟨hx,hi,hj⟩ r e
  exact h.third K hx ij (Ne.symm ki) (Ne.symm kj) p q (Or.inr ⟨r,rfl⟩) hi hj (rational_active K e)

end
end Tame.Ray.Box

end
