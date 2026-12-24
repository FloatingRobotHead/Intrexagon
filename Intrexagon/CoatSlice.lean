module

public import Intrexagon.CoatChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Coat
open Set Function Filter Topology Metric Sides
noncomputable section
variable {X : Type*} [TopologicalSpace X] {f d : X → ℝ} {x : X} {z : X × ℝ}
open WeakSakuma Brown
variable {Z : Type*} [TopologicalSpace Z] {h : Z → X} {A : Layer f} {s t : ℝ} {u v : Z}

structure Full (A : Layer f) (h : Z → X) : Prop where
  c : Continuous h
  inj : Injective h
  onto : range h = skin f
  pos : ∀ u, 0 < A.d (h u)

def cut (A : Layer f) (h : Z → X) (u : Z) (s : ℝ) := A.J (h u,s * A.d (h u))

namespace Full
variable (k : Full A h)
include k

theorem zero (u) : f (h u) = 0 := show h u ∈ skin f by rw [← k.onto]; exact mem_range_self _

theorem data (u) (m : s ∈ Icc (0:ℝ) 1) : (h u,s*A.d (h u)) ∈ band f A.d :=
  ⟨k.zero u,mul_nonneg m.1 (A.pos _),mul_le_of_le_one_left (A.pos _) m.2⟩

theorem start (u) : cut A h u 0 = h u := by rw [cut,zero_mul,A.start _ (k.zero u)]

theorem unique (m : s ∈ Icc (0:ℝ) 1) (n : t ∈ Icc (0:ℝ) 1)
    (e : cut A h u s = cut A h v t) : u = v ∧ s = t := by
  have i := A.inj (k.data _ m) (k.data _ n) e
  have j : u = v := k.inj (congrArg Prod.fst i)
  subst v
  exact ⟨rfl,mul_right_cancel₀ (k.pos u).ne' (congrArg Prod.snd i)⟩

theorem nonneg (m : s ∈ Icc (0:ℝ) 1) : 0 ≤ f (cut A h u s) := front A (k.data _ m)

theorem on_face (m : s ∈ Icc (0:ℝ) 1) : f (cut A h u s) = 0 ↔ s = 0 := by
  unfold cut
  rw [base_iff _ (k.data _ m)]
  simp only [mul_eq_zero,(k.pos u).ne',or_false]

theorem inward (m : s ∈ Ico (0:ℝ) 1) : f (A.E.symm (cut A h u s)) < 0 := by
  have e := k.data u (Ico_subset_Icc_self m)
  apply lt_of_le_of_ne (back A e)
  intro j
  exact (mul_lt_of_lt_one_left (k.pos u) m.2).ne ((end_iff A e).mp j)

theorem fills (m : 0 ≤ f x) (n : f (A.E.symm x) < 0) :
    ∃ u, ∃ t ∈ Ico (0:ℝ) 1, cut A h u t = x := by
  obtain ⟨⟨y,t⟩,e,rfl⟩ := (A.covers x).mpr ⟨m,n.le⟩
  obtain ⟨u,rfl⟩ : y ∈ range h := by rw [k.onto]; exact e.1
  have l : t < A.d (h u) := lt_of_le_of_ne e.2.2 (mt (end_iff _ e).mpr n.ne)
  have p := k.pos u
  exact ⟨u,t/A.d (h u),⟨div_nonneg e.2.1 p.le,(div_lt_one p).mpr l⟩,
    by rw [cut,div_mul_cancel₀ _ p.ne']⟩

theorem run {Y : Type*} [TopologicalSpace Y] {p : Y → Z} {w : Y → ℝ}
    {U : Set Y} (c : Continuous p) (d : Continuous w) (m : MapsTo w U (Icc 0 1)) :
    ContinuousOn (fun y => cut A h (p y) (w y)) U :=
  A.c.comp ((k.c.comp c).prodMk (d.mul (A.cd.comp (k.c.comp c)))).continuousOn
    (fun y t => k.data _ (m t))

end Full
end
end Tame.Coat

end
