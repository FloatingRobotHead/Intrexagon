module

public import Intrexagon.ViewShift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord
open scoped NNReal
noncomputable section

def pairs (J : Camera) (K : Knot) (p : ℝ) (S T : Set ℝ) :=
  S ×ˢ T ∩ {w : Marks | proj J K p w.1 = proj J K p w.2}

def abscissa (J : Camera) (K : Knot) (p : ℝ) (w : Marks) :=
  (proj J K p w.1).1

def common (J : Camera) (K : Knot) (p : ℝ) (S T : Set ℝ) :=
  (fun w : Marks => proj J K p w.1) '' pairs J K p S T

structure Patch (J : Camera) (K : Knot) (p : ℝ) (M : ℝ≥0) (S T : Set ℝ) : Prop where
  cs : IsCompact S
  ct : IsCompact T
  ls : ∀ i ∈ S, front J K p i
  lt : ∀ j ∈ T, front J K p j
  nz : ∀ i ∈ S, ∀ j ∈ T, alt J K p i ≠ alt J K p j
  first : ∀ i ∈ S, ∀ᶠ u in 𝓝 i, ∀ j ∈ T, ConeBound J K p M u j
  second : ∀ j ∈ T, ∀ᶠ u in 𝓝 j, ∀ i ∈ S, ConeBound J K p M i u

variable {J : Camera} {K : Knot} {p : ℝ} {S T : Set ℝ} {M : ℝ≥0}

theorem proj_cont (a : ∀ i ∈ S, front J K p i) : ContinuousOn (proj J K p) S :=
  fun i m => ((a i m).near tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).2.2

theorem Patch.cont (h : Patch J K p M S T) :
    ContinuousOn (fun w : Marks => proj J K p w.1) (pairs J K p S T) :=
  (proj_cont h.ls).comp continuous_fst.continuousOn (fun _ m => m.1.1)

theorem Patch.compact (h : Patch J K p M S T) : IsCompact (pairs J K p S T) := by
  have cp := h.cs.prod h.ct
  have c : ContinuousOn (fun w : Marks => proj J K p w.1 - proj J K p w.2) (S ×ˢ T) :=
    ((proj_cont h.ls).comp continuous_fst.continuousOn (show MapsTo Prod.fst (S ×ˢ T) S from fun _ m => m.1)).sub
      ((proj_cont h.lt).comp continuous_snd.continuousOn (show MapsTo Prod.snd (S ×ˢ T) T from fun _ m => m.2))
  have eq : pairs J K p S T = S ×ˢ T ∩ (fun w : Marks => proj J K p w.1 - proj J K p w.2)
      ⁻¹' {0} := by ext; simp [pairs,sub_eq_zero]
  rw [eq]
  exact cp.of_isClosed_subset (c.preimage_isClosed_of_isClosed cp.isClosed isClosed_singleton)
    inter_subset_left

theorem Patch.common_compact (h : Patch J K p M S T) : IsCompact (common J K p S T) :=
  h.compact.image_of_continuousOn h.cont

theorem Patch.lower (h : Patch J K p M S T) {u v : Pt} (a : u ∈ common J K p S T)
    (b : v ∈ common J K p S T) : u.2 - v.2 ≤ M * |u.1-v.1| := by
  obtain ⟨i,mi,rfl⟩ := a
  obtain ⟨j,mj,rfl⟩ := b
  have e : proj J K p j.1 = proj J K p j.2 := mj.2
  dsimp only
  rw [e]
  exact (h.first _ mi.1.1).self_of_nhds _ mj.1.2

theorem Patch.lip (h : Patch J K p M S T) {u v : Pt} (a : u ∈ common J K p S T)
    (b : v ∈ common J K p S T) : dist u.2 v.2 ≤ M * dist u.1 v.1 := by
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have r := h.lower b a
  rw [abs_sub_comm] at r
  exact ⟨by linarith only [r],h.lower a b⟩

theorem Patch.graph (h : Patch J K p M S T) :
    ∃ g : ℝ → ℝ, LipschitzWith M g ∧
      Lifts J K p (pairs J K p S T) (abscissa J K p) g := by
  let D := common J K p S T
  let U := Prod.fst '' D
  have full (x : ℝ) : ∃ y, x ∈ U → (x,y) ∈ D := by
    by_cases hx : x ∈ U
    · obtain ⟨⟨u,v⟩,m,rfl⟩ := hx
      exact ⟨v,fun _ => m⟩
    exact ⟨0,fun m => (hx m).elim⟩
  choose g r using full
  have l : LipschitzOnWith M g U := lipschitzOnWith_iff_dist_le_mul.mpr
    (fun x hx y hy => h.lip (r x hx) (r y hy))
  obtain ⟨G,lg,on⟩ := l.extend_real
  have eq (w) (m : w ∈ pairs J K p S T) :
      proj J K p w.1 = (abscissa J K p w,G (abscissa J K p w)) := by
    have z : proj J K p w.1 ∈ D := mem_image_of_mem (fun v : Marks => proj J K p v.1) m
    have a : abscissa J K p w ∈ U := mem_image_of_mem Prod.fst z
    rw [← on a]
    refine Prod.ext rfl (dist_le_zero.mp ?_)
    have b := h.lip z (r _ a)
    simpa [abscissa] using b
  exact ⟨G,lg,fun _ a => ⟨h.ls _ a.1.1,h.lt _ a.1.2⟩,eq,fun w m =>
    (show proj J K p w.1 = proj J K p w.2 from m.2).symm.trans (eq _ m),
    fun _ a => h.nz _ a.1.1 _ a.1.2⟩

end
end Tame.Graph

end
