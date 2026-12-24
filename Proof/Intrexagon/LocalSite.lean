module

public import Intrexagon.OrdinaryMoves

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def Windows (f : ℝ → Strip) (D : Set ℝ) (b : ℝ) :=
  ∀ i ∈ D, (f i).2 = (f b).2 →
    ∃ a c, a < c ∧ Icc a c ⊆ D ∧ Icc a c ∈ 𝓝[D] i ∧ (i = b → a = b ∨ c = b)

structure Site (f : ℝ → Strip) (A b C : ℝ) (P Q : Set ℝ) (F : Set Strip) : Prop where
  cut : b ∈ Ioo A C
  tk : Pieces f (Icc A C) P Q
  thin : ∀ v, Thin f (Icc A C) v
  closed : IsClosed F
  slab : SafeSlab F
  avoid : f b ∉ F
  room : EndRoom f P Q b F
  compact : IsCompact (insert b P) ∧ IsCompact (insert b Q)
  windows : Windows f (insert b P) b ∧ Windows f (insert b Q) b
  dis : Disjoint P Q
  cover : ∀ i ∈ Icc A C, (f i).2 = (f b).2 → i ∈ insert b P ∪ insert b Q

def LocalMotion (f : ℝ → Strip) (b : ℝ) (P Q : Set ℝ) (F : Set Strip) :=
  ∀ δ > 0, ∃ M : Strip ≃ₜ Strip, PL.Made M ∧ Stack.Small M δ ∧ EqOn M id F ∧
    (∀ x : Strip, δ ≤ dist x.2 (f b).2 → M x = x) ∧
    WholeBefore (M ∘ f) (insert b P) (insert b Q)

variable {A b C e l : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip}

theorem Site.sub (h : Site f A b C P Q F) :
    insert b P ⊆ Icc A C ∧ insert b Q ⊆ Icc A C :=
  ⟨insert_subset (Ioo_subset_Icc_self h.cut) h.tk.first,
   insert_subset (Ioo_subset_Icc_self h.cut) h.tk.last⟩

theorem endpoint_windows (l : A < C) (e : A = b ∨ C = b) : Windows f (Icc A C) b :=
  fun _ _ _ => ⟨A,C,l,Subset.rfl,self_mem_nhdsWithin,fun _ => e⟩

theorem Windows.neg (w : Windows f D b) : Windows (-f) D b :=
  fun _ m e => w _ m (neg_injective e)

end
end Tame.Tip

end
