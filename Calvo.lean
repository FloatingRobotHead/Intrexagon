module

public import Input

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Direct
open Set Filter Topology Matrix
noncomputable section

private lemma along {f : Time → V6} (cf : Continuous f)
    (emb : ∀ t, Function.Injective (polygonMap (f t))) (k : Knotted (f 0)) :
    ∀ t, Knotted (f t) := by
  intro t
  have z := embedded_hexagon_path (fun s : Time => f (s * t))
    (cf.comp (continuous_id.mul continuous_const)) (fun _ => emb _)
  simp only [zero_mul, one_mul] at z
  obtain ⟨H,_,_,_,e⟩ := z
  refine ⟨emb t, ?_⟩
  rintro ⟨G,g⟩
  exact k.2 ⟨(H 1).trans G,(image_comp G (H 1) _).trans ((congrArg _ e).trans g)⟩

private def vol (a b c d : Space) :=
  (Matrix.of ![(b-a).ofLp,(c-a).ofLp,(d-a).ofLp]).det

private lemma nonzero {v : V6} (k : Knotted v) (t : Time) :
    vol (v 0) (v 1) (v 2) (edge (v 3) (v 5) t) ≠ 0 := by
  intro z
  obtain ⟨w,ne,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  let H : Form :=
    { toFun := fun x => x.ofLp ⬝ᵥ w
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  have hn : H ≠ 0 := by
    intro hz
    apply ne
    funext i
    have a := LinearMap.congr_fun hz (EuclideanSpace.single i 1)
    change Pi.single i (1:ℝ) ⬝ᵥ w = 0 at a
    simpa using a
  have b : H (v 1 - v 0) = 0 := congrFun e 0
  have c : H (v 2 - v 0) = 0 := congrFun e 1
  have d : H (edge (v 3) (v 5) t - v 0) = 0 := congrFun e 2
  rw [map_sub] at b c d
  rw [edgeH] at d
  have ns (i : Fin 6) := noSplitK (k.rotate i) (s:=H (v 0)) hn
  norm_num [Fin.forall_fin_succ] at ns
  have h : (0 < H (v 3)-H (v 0) ∧ 0 < H (v 5)-H (v 0)) ∨
      (H (v 3)-H (v 0) < 0 ∧ H (v 5)-H (v 0) < 0) := by grind
  rcases h with h|h <;> rcases le_total (H (v 3)) (H (v 5)) with g|g <;>
    nlinarith [t.property.1,t.property.2]

private def up (v : V6) := 0 < vol (v 0) (v 1) (v 2) (v 3)

private lemma signs {g : Time → ℝ} (cg : Continuous g) (nz : ∀ t, g t ≠ 0) :
    0 < g 0 ↔ 0 < g 1 := by
  constructor <;> intro h <;> by_contra! e
  · obtain ⟨t,z⟩ := intermediate_value_univ₂ cg continuous_const e h.le
    exact nz t z
  obtain ⟨t,z⟩ := intermediate_value_univ₂ cg continuous_const e h.le
  exact nz t z

private lemma shift {v : V6} (k : Knotted v) :
    up (fun i => v (i+1)) ↔ ¬ up v := by
  let w : V6 := fun i => v (i+1)
  have c := signs (g:=fun t => vol (w 0) (w 1) (w 2) (edge (w 3) (w 5) t))
    (by simp only [vol,det_fin_three,of_apply,cons_val,edge]; fun_prop) (nonzero (k.rotate 1))
  have e : vol (v 1) (v 2) (v 3) (v 0) = -vol (v 0) (v 1) (v 2) (v 3) := by
    simp only [vol,det_fin_three,of_apply,cons_val,PiLp.sub_apply]
    ring
  have n := nonzero k 0
  norm_num [edge] at c n
  change up w ↔ 0 < vol (v 1) (v 2) (v 3) (v 0) at c
  rw [e,neg_pos] at c
  exact c.trans (by unfold up; grind)

theorem calvo {v : V6} (k : Knotted v) (f : Time → V6)
    (cf : Continuous f) (start : f 0 = v)
    (finish : f 1 = (fun i => v (i+1)) ∨ f 1 = (fun i => v (-i))) :
    ∃ t, ¬ Function.Injective (polygonMap (f t)) := by
  by_contra! emb
  have a := along cf emb (by rwa [start])
  have h : up (f 0) ↔ up (f 1) := by
    apply signs (g:=fun t => vol (f t 0) (f t 1) (f t 2) (f t 3))
    · simp only [vol,det_fin_three,of_apply,cons_val]; fun_prop
    intro t
    simpa [edge] using nonzero (a t) 0
  rw [start] at h
  rcases finish with e|e <;> rw [e] at h
  · exact iff_not_self (h.trans (shift k))
  have r : up (fun i => v (-i)) ↔ up (fun i => v (i+3)) := by
    change (0 < vol (v 0) (v 5) (v 4) (v 3)) ↔ 0 < vol (v 3) (v 4) (v 5) (v 0)
    simp only [vol,det_fin_three,of_apply,cons_val,PiLp.sub_apply]
    ring_nf
  have s := shift (k.rotate 1)
  have t := shift (k.rotate 2)
  simp only [add_assoc] at s t
  exact iff_not_self (h.trans (r.trans (t.trans (not_congr (s.trans
    ((not_congr (shift k)).trans not_not))))))

end
end Tame.Direct

namespace Tame
open Set Direct

theorem forced_collision (A : IntrexagonTheorem) (K : Knot)
    (kn : ¬ IsUnknot (range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ f : Time → V6, Continuous f →
        f 0 = K.curve ∘ t →
        (f 1 = (fun i => K.curve (t (i+1))) ∨ f 1 = (fun i => K.curve (t (-i)))) →
          ∃ s, ¬ Function.Injective (polygonMap (f s)) := by
  obtain ⟨t,o,m,tr⟩ := A K kn
  exact ⟨t,o,m,tr,calvo (knotted tr)⟩
end Tame

end
