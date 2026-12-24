module

public import Intrexagon.SectionCross

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord Level
noncomputable section

variable {S : Set ℝ} {E : ℝ → Prop} {i L R u c d h : ℝ} {C D : Pt} {P : ℝ → Pt}

theorem closed_trace (E : ℝ → Prop) : IsClosed {i | TraceOf E i} := by
  have e : {i | TraceOf E i} = closure {x | ∀ᶠ u in 𝓝 x, E u} := by
    ext i
    rw [Set.mem_ofPred_eq,mem_closure_iff_frequently]; rfl
  rw [e]
  exact isClosed_closure

theorem within_trace (lt : L < R) (m : i ∈ Icc L R) (g : ∀ᶠ x in 𝓝[Icc L R] i, E x) :
    TraceOf E i := by
  have v : ∃ᶠ x in 𝓝 i, x ∈ Ioo L R :=
    mem_closure_iff_frequently.mp (by rwa [closure_Ioo lt.ne])
  apply (v.and_eventually (eventually_nhdsWithin_iff.mp g).eventually_nhds).mono
  intro x h
  filter_upwards [isOpen_Ioo.mem_nhds h.1,h.2] with y r s
  exact s (Ioo_subset_Icc_self r)

def FreeAt (P : ℝ → Pt) (S : Set ℝ) (C D : Pt) :=
  ∀ i ∈ S, P i = D → ¬ TraceOf (fun u => across (D-C) C (P u) = 0) i

theorem clean_near (cf : ContinuousOn P (Icc L R)) (lt : L < R)
    (e : FreeAt P (Icc L R) C D) :
    ∀ᶠ u in 𝓝 1, CleanCut P (Icc L R) (D-C) (point C (D-C) u) := by
  let E := fun u => across (D-C) C (P u) = 0
  let A := Icc L R ∩ {i | TraceOf E i}
  have ca : IsCompact A := isCompact_Icc.inter_right (closed_trace E)
  have cl := (ca.image_of_continuousOn (cf.mono inter_subset_left)).isClosed
  have miss : point C (D-C) 1 ∈ (P '' A)ᶜ := by
    rw [point,one_smul,add_sub_cancel]
    rintro ⟨i,⟨mi,tr⟩,eq⟩
    exact e i mi eq tr
  have cp : Continuous (point C (D-C)) := by unfold point; fun_prop
  filter_upwards [(cp.tendsto _).eventually (cl.isOpen_compl.mem_nhds miss)] with u n
  intro i m a g
  apply n
  refine ⟨i,⟨m,within_trace lt m ?_⟩,a⟩
  exact g.mono fun _ y => (across_point _ _ _ _).symm.trans y

theorem close_chord (cf : ContinuousOn P (Icc L R)) (lt : L < R) (ne : D ≠ C)
    (e : FreeAt P (Icc L R) C D) (m : D ∈ interior (convexHull ℝ (P '' Icc L R)))
    (c : ℝ) (dh : d < h) {Z : ℝ → ℝ} (highs : ∀ i ∈ Icc L R, h < Z i) :
    ∃ i ∈ Icc L R, ∃ j ∈ Icc L R, i ≠ j ∧ Cross (P i) (P j) C D (Z i) (Z j) c d := by
  have cp : Continuous (point C (D-C)) := by unfold point; fun_prop
  have v : ∀ᶠ u in 𝓝 1, point C (D-C) u ∈ interior (convexHull ℝ (P '' Icc L R)) :=
    (cp.tendsto _).eventually (isOpen_interior.mem_nhds
      (by simpa only [point,one_smul,add_sub_cancel] using m))
  have f : Continuous (fun u => u*d + (1-u)*c) := by fun_prop
  have b : ∀ᶠ u in 𝓝 (1:ℝ), u*d + (1-u)*c < h :=
    (f.tendsto _).eventually (gt_mem_nhds (by simpa using dh))
  have r : ∃ᶠ u in 𝓝 (1:ℝ), u < 1 := by
    exact mem_closure_iff_frequently.mp (show (1:ℝ) ∈ closure (Iio (1:ℝ)) by simp)
  obtain ⟨u,⟨⟨⟨⟨g,i⟩,n⟩,a⟩,w⟩⟩ :=
    ((((r.and_eventually v).and_eventually b).and_eventually (clean_near cf lt e)).and_eventually
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))).exists
  exact high_chord cf isPreconnected_Icc ne i a ⟨w,g,n⟩ highs

end
end Tame.Section

end
