module

public import Intrexagon.SectionBound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Section
open Set Filter Topology Chord
noncomputable section

def along (V T P : Pt) := V.1*(P.1-T.1)+V.2*(P.2-T.2)
def across (V T P : Pt) := det (P-T) V
def norm2 (V : Pt) := V.1^2+V.2^2
def point (C V : Pt) (s : ℝ) := C+s • V

variable {F G : Pt → ℝ} {f : ℝ → Pt} {S : Set ℝ} {V T P C : Pt} {M u : ℝ}

theorem no_bound (L Y : Pt →ₗ[ℝ] ℝ) (m : T ∈ convexHull ℝ (f '' S)) :
    ¬ StrictBound (fun i => L (f i - T)) (fun i => Y (f i - T)) S := by
  rintro ⟨b,h⟩
  let Z := L - b • Y
  have sub : f '' S ⊆ {x | Z x < Z T} := by
    rintro _ ⟨i,mi,rfl⟩
    change Z (f i) < Z T
    rw [← sub_neg,← map_sub]
    exact sub_neg.mpr (h i mi)
  exact lt_irrefl (Z T) (convexHull_min sub (convex_halfSpace_lt Z.isLinear _) m)

theorem positive_mark (m : T ∈ interior (convexHull ℝ (f '' S)))
    (Y : Pt →ₗ[ℝ] ℝ) (d : 0 < Y V) : ∃ i ∈ S, 0 < Y (f i - T) := by
  by_contra! h
  have sub : f '' S ⊆ {x | Y x ≤ Y T} := by
    rintro _ ⟨i,mi,rfl⟩
    change Y (f i) ≤ Y T
    simpa only [map_sub,sub_nonpos] using h i mi
  have c : Continuous (point T V) := by unfold point; fun_prop
  have g := (c.tendsto 0).eventually (isOpen_interior.mem_nhds
    (show point T V 0 ∈ interior (convexHull ℝ (f '' S)) from by simpa [point] using m))
  obtain ⟨x,a,p⟩ := ((g.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have le : Y (point T V x) ≤ Y T :=
    convexHull_min sub (convex_halfSpace_le Y.isLinear _) (interior_subset a)
  rw [point,map_add,map_smul,smul_eq_mul,add_le_iff_nonpos_right] at le
  exact le.not_gt (mul_pos p d)

theorem resolve (nz : det V W ≠ 0) (X : Pt) :
    C + (det (X-C) W / det V W) • V + (det V (X-C) / det V W) • W = X := by
  rw [add_assoc,div_eq_inv_mul,div_eq_inv_mul,← smul_smul,← smul_smul,← smul_add,
    expand_det,inv_smul_smul₀ nz,add_sub_cancel]

theorem across_eq (V T : Pt) : across V T = fun P => Graph.form V.2 (-V.1) (P-T) := by
  funext P
  exact det_form _ _

theorem norm2_pos (n : V ≠ 0) : 0 < norm2 V := by
  by_cases a : V.1 = 0
  · have b : V.2 ≠ 0 := fun h => n (Prod.ext a h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero b)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero a) (sq_nonneg _)

theorem along_norm (V : Pt) : Graph.form V.1 V.2 V = norm2 V := by
  simp only [Graph.form_apply,norm2,sq]

theorem coordinates (n : V ≠ 0) (a : along V T P = 0) (b : across V T P = 0) : P = T := by
  have nz : det (V.2,-V.1) V ≠ 0 := by
    simpa only [det,neg_mul,sub_neg_eq_add,add_comm,norm2,sq] using (norm2_pos n).ne'
  have e : det (V.2,-V.1) (P-T) = 0 := by
    simpa only [det,neg_mul,sub_neg_eq_add,Prod.fst_sub,Prod.snd_sub,add_comm,along] using a
  have k := resolve (C := T) nz P
  rw [e,show det (P-T) V = 0 from b,zero_div,zero_smul,zero_smul,add_zero,add_zero] at k
  exact k.symm

theorem across_point (V C : Pt) (s : ℝ) (P : Pt) :
    across V (point C V s) P = across V C P := by
  have e : Graph.form V.2 (-V.1) V = 0 := by
    rw [Graph.form_apply,neg_mul,mul_comm,add_neg_cancel]
  simp only [across_eq,point,← sub_sub,map_sub,map_smul,e,smul_zero,sub_zero]

theorem interior_sides (n : V ≠ 0) (m : T ∈ interior (convexHull ℝ (f '' S))) :
    (∃ i ∈ S, 0 < across V T (f i)) ∧ (∃ j ∈ S, across V T (f j) < 0) := by
  let Y := Graph.form V.2 (-V.1)
  have p : 0 < Y (V.2,-V.1) := by
    simpa only [Y,Graph.form_apply,neg_mul_neg,add_comm,norm2,sq] using norm2_pos n
  rw [across_eq]
  refine ⟨positive_mark m Y p,?_⟩
  simpa only [LinearMap.neg_apply,neg_pos] using
    positive_mark m (-Y) (V := -(V.2,-V.1)) (by rw [LinearMap.neg_apply,map_neg,neg_neg]; exact p)

def CleanCut (f : ℝ → Pt) (S : Set ℝ) (V T : Pt) :=
  ∀ i ∈ S, f i = T → (∀ᶠ v in 𝓝[S] i, across V T (f v) = 0) → False

theorem CleanCut.clear (r : CleanCut f S V T) (n : V ≠ 0) :
    Clear (along V T ∘ f) (across V T ∘ f) S :=
  fun i m a b => r i m (coordinates n a (b.self_of_nhdsWithin m)) b

theorem cut_chord (cf : ContinuousOn f S) (s : IsPreconnected S)
    (n : V ≠ 0) (m : T ∈ interior (convexHull ℝ (f '' S)))
    (r : CleanCut f S V T) (pos : 0 < u) :
    ∃ i ∈ S, 0 < across V T (f i) ∧ ∃ j ∈ S, across V T (f j) < 0 ∧
      0 ≤ score (along V T ∘ f) (across V T ∘ f) u i j ∧
      0 ≤ score (-(along V T ∘ f)) (across V T ∘ f) u i j := by
  obtain ⟨⟨i,a,p⟩,⟨j,b,h⟩⟩ := interior_sides n m
  have ca : Continuous (along V T) := by unfold along; fun_prop
  have ch : Continuous (across V T) := by unfold across det; fun_prop
  have mem := interior_subset m
  refine transverse pos s (ca.comp_continuousOn cf) (ch.comp_continuousOn cf)
    (r.clear n) a p b h ?_ ?_
  · rw [across_eq]
    exact no_bound (Graph.form V.1 V.2) (Graph.form V.2 (-V.1)) mem
  rw [across_eq]
  exact no_bound (-(Graph.form V.1 V.2)) (Graph.form V.2 (-V.1)) mem

end
end Tame.Section

end
