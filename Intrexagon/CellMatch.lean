module

public import Intrexagon.CellLimit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Cells
open Set Filter Topology Metric
noncomputable section
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {U : Set X} {V : Set Y} {H : ℕ → X ≃ₜ Y} {B : ℕ → Set (Set X)}

def Follows (U : Set X) (V : Set Y) (h : X ≃ₜ Y) (A : Set (Set X)) : Prop :=
  (∀ x ∈ U, ∃ C ∈ A, x ∈ C ∧ (V ∩ h '' C).Nonempty) ∧
  (∀ y ∈ V, ∃ C ∈ A, y ∈ h '' C ∧ (U ∩ C).Nonempty)

def Tight (h : X ≃ₜ Y) (A : Set (Set X)) (ε : ℝ) : Prop :=
  ∀ C ∈ A, ∀ x ∈ C, ∀ y ∈ C, dist x y < ε ∧ dist (h x) (h y) < ε

def Stays (h g : X ≃ₜ Y) (A : Set (Set X)) : Prop :=
  ∀ x, h x = g x ∨ ∃ C ∈ A, x ∈ C ∧ g x ∈ h '' C

structure Shrinking (U : Set X) (V : Set Y) (H : ℕ → X ≃ₜ Y) (B : ℕ → Set (Set X)) : Prop where
  tracks : ∀ n, Follows U V (H n) (B n)
  stable : ∀ n m, n ≤ m → Stays (H n) (H m) (B n)
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Tight (H n) (B n) ε

theorem Shrinking.controls (s : Shrinking U V H B) :
    Control (fun n => H n) ∧ Control (fun n => (H n).symm) := by
  constructor
  · intro ε pos
    filter_upwards [s.small ε pos] with n t m e x
    rcases s.stable _ _ e x with a|⟨C,c,b,y,d,r⟩
    · rwa [a,dist_self]
    exact r ▸ (t C c x b y d).2
  intro ε pos
  filter_upwards [s.small ε pos] with n t m e y
  rcases s.stable _ _ e ((H m).symm y) with a|⟨C,c,b,x,d,r⟩
  · rw [Homeomorph.apply_symm_apply] at a
    rwa [← (H n).eq_symm_apply.mpr a,dist_self]
  rw [Homeomorph.apply_symm_apply] at r
  rw [← (H n).eq_symm_apply.mpr r]
  exact (t C c x d _ b).1

theorem Shrinking.matching [CompleteSpace X] [CompleteSpace Y] (s : Shrinking U V H B)
    (c : IsClosed U) (d : IsClosed V) :
    ∃ M : X ≃ₜ Y, M '' U = V ∧ TendstoUniformly (fun n => H n) M atTop ∧
      TendstoUniformly (fun n => (H n).symm) M.symm atTop := by
  obtain ⟨M,a,b⟩ := uniform_pair (H:=H) s.controls.1 s.controls.2
  refine ⟨M,Subset.antisymm ?_ ?_,a,b⟩
  · rintro _ ⟨x,u,rfl⟩
    rw [← d.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε p
    obtain ⟨n,t,q⟩ := ((s.small _ (half_pos p)).and
      (Metric.tendstoUniformly_iff.mp a _ (half_pos p))).exists
    obtain ⟨C,m,i,_,v,z,k,rfl⟩ := (s.tracks n).1 x u
    exact ⟨_,v,lt_of_le_of_lt (dist_triangle _ _ _) (add_halves ε ▸
      (add_lt_add (q x) (t C m x i z k).2))⟩
  intro y v
  refine ⟨M.symm y,?_,M.apply_symm_apply _⟩
  rw [← c.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε p
  obtain ⟨n,t,q⟩ := ((s.small _ (half_pos p)).and
    (Metric.tendstoUniformly_iff.mp b _ (half_pos p))).exists
  obtain ⟨C,m,⟨x,i,rfl⟩,z,u,k⟩ := (s.tracks n).2 y v
  have h := q (H n x)
  rw [Homeomorph.symm_apply_apply] at h
  exact ⟨z,u,lt_of_le_of_lt (dist_triangle _ x _) (by
    simpa only [add_halves] using add_lt_add h (t C m x i z k).1)⟩

end
end Tame.Cells

end
