module

public import Intrexagon.BothOrders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Support
open Placed Filter Topology Set
noncomputable section

def Initial (g : ℝ → ℝ) (j l : ℝ) :=
  (∃ x ∈ Ioo j l, g x ≠ 0) ∧
  ∀ r ∈ Ioc j l, (∃ x ∈ Ioo j r, g x ≠ 0) → ∃ x ∈ Ioo j r, 0 < g x

def Far (g : ℝ → ℝ) (a c : ℝ) := Plus g a ∨ Minus g c
def Full (g : ℝ → ℝ) (a c : ℝ) := Far g a c ∧ Far (-g) a c

variable {J : Camera} {K : Knot} {g : ℝ → ℝ} {p i j k l : ℝ}

@[simp] theorem plus_neg (g : ℝ → ℝ) (i : ℝ) : Plus (-g) i ↔ Minus g i := by
  simp [Plus,Minus]
@[simp] theorem minus_neg (g : ℝ → ℝ) (i : ℝ) : Minus (-g) i ↔ Plus g i := by
  simp [Plus,Minus]

private theorem force_side (jk : j < k) (kl : k < l) (gk : g k = 0) (init : Initial g j l)
    (miss : ¬ ∃ x ∈ Ioo j k, 0 < g x) (mk : Minus g k) :
    Plus g k ∧ ∃ x ∈ Ioo k l, g x < 0 := by
  have flat (x) (hx : x ∈ Ioo j k) : g x = 0 := by
    by_contra ne
    exact miss (init.2 k ⟨jk,kl.le⟩ ⟨x,hx,ne⟩)
  have every (v) (kv : k < v) : ∃ x ∈ Ioo j v, g x < 0 := by
    obtain ⟨x,xm,neg⟩ := frequently_iff.mp mk (Ioo_mem_nhds jk kv)
    exact ⟨x,xm,neg⟩
  have near : ∀ v, k < v → v ≤ l → ∃ x ∈ Ioo j v, 0 < g x := by
    intro v kv vl
    obtain ⟨x,hx,nx⟩ := every v kv
    exact init.2 v ⟨jk.trans kv,vl⟩ ⟨x,hx,nx.ne⟩
  constructor
  · unfold Plus
    rw [frequently_iff]
    intro U hU
    obtain ⟨a,b,⟨ak,kb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    obtain ⟨x,⟨jx,xb⟩,pos⟩ := near (min b l) (lt_min kb kl) (min_le_right _ _)
    have kx : k ≤ x := le_of_not_gt fun xk => miss ⟨x,⟨jx,xk⟩,pos⟩
    exact ⟨x,sub ⟨ak.trans_le kx,xb.trans_le (min_le_left _ _)⟩,pos⟩
  · obtain ⟨x,⟨jx,xl⟩,neg⟩ := every l kl
    have kx : k < x := by
      rcases lt_trichotomy k x with e|rfl|e
      · exact e
      · exact (neg.ne gk).elim
      · exact (neg.ne (flat x ⟨jx,e⟩)).elim
    exact ⟨x,⟨kx,xl⟩,neg⟩

theorem same_level (jk : j < k) (kl : k < l) (gk : g k = 0)
    (init : Initial g j l) (av : Available₁ g i j k l) :
    Success g i j k l ∨ Success (-g) i j k l := by
  by_cases mid : ∃ x ∈ Ioo j k, 0 < g x
  · obtain ⟨x,⟨jx,xk⟩,pos⟩ := mid
    exact Or.inl ⟨x,pos,Or.inl ⟨jx,xk,av⟩⟩
  rcases av.2 with pi | mk
  · obtain ⟨x,⟨jx,xl⟩,pos⟩ := init.2 l ⟨jk.trans kl,le_rfl⟩ init.1
    have kx : k < x := by
      rcases lt_trichotomy k x with e|rfl|e
      · exact e
      · exact (pos.ne' gk).elim
      · exact (mid ⟨x,⟨jx,e⟩,pos⟩).elim
    exact Or.inl ⟨x,pos,Or.inr (Or.inr ⟨kx,xl,Or.inl ⟨pi,av.1⟩⟩)⟩
  · obtain ⟨pk,x,⟨kx,xl⟩,neg⟩ := force_side jk kl gk init mid mk
    right
    refine ⟨x,by simpa using neg,Or.inr (Or.inr ⟨kx,xl,Or.inr ?_⟩)⟩
    simpa using And.intro pk av.1

theorem Rules.guard (h : Rules J K p) (z : Linked J K i j k l p)
    (init : Initial (signal J K p) j l)
    (near : Far (signal J K p) l j) (far : Far (signal J K p) i k) :
    Minor.HasCertificate K := by
  obtain ⟨_,_,_,_,_,_,_,_,on,_⟩ := z.two
  exact h i j k l z (same_level z.jk z.kl on.level init ⟨near,far⟩)

end
end Tame.Support

end
