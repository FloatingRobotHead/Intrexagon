module

public import LineJoinAccess
public import Tame.Realization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Cluster.Lateral
open Set Filter Topology Realization Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
  {E : PlaneEquation A.P} {a other : ℝ} {c : A.Cluster m n E a other} (B : c.Lateral)
  {p : Fin 5 → ℝ} {i j k : Fin 5}

theorem pinned_scale (h : Fin 5 → ℝ) (n : Space) (hi : h i = 0) (hj : h j = 0)
    (ki : k ≠ i) (kj : k ≠ j)
    (plane : ∀ b, K.curve (p b) ∈ A.P) (line : ∀ b, B.F (K.curve (p b)) = B.d)
    (ac : ∀ b, b ≠ k → b ≠ i → b ≠ j → c.across (K.curve (p b)))
    (U : Set (Fin 5 → ℝ)) (V : Set (Fin 5 → Space))
    (hu : U ∈ 𝓝 p) (hv : V ∈ 𝓝 (fun b => K.curve (p b) + h b • n)) :
    ∀ᶠ s in 𝓝 (p k), K.curve s ∈ A.P → B.F (K.curve s) ≠ B.d →
    ∃ (r : ℝ) (v : Fin 5 → ℝ), r ≠ 0 ∧ v ∈ U ∧ v i = p i ∧ v j = p j ∧ v k = s ∧
      (∀ b, K.curve (v b) ∈ A.P) ∧
      (fun b => scale B.F B.d n r⁻¹ (K.curve (v b))) ∈ V := by

  let w (z : ℝ) := Function.update h k z
  let W (q : ℝ × (Fin 5 → ℝ)) (b) :=
    K.curve (q.2 b) + (w q.1 b - B.height (q.2 b)) • n
  have zero (b) : B.height (p b) = 0 := sub_eq_zero.mpr (line b)
  have cw : Continuous (fun z => w z) := continuous_const.update k continuous_id
  have c : Continuous W := by
    have a := K.continuous
    have b := B.continuous
    unfold W
    fun_prop
  have m : W ⁻¹' V ∈ 𝓝 (h k,p) :=
    (c.tendsto (h k,p)) (show V ∈ 𝓝 (W (h k,p)) by simpa [W,w,zero] using hv)
  obtain ⟨D,d,U',u,su⟩ := mem_nhds_prod_iff.mp m
  obtain ⟨z,dz,nz⟩ := mem_closure_iff_nhds.mp (dense_compl_singleton (0:ℝ) (h k)) _ d
  have hk : w z k ≠ 0 := by rw [show w z k = z from Function.update_self ..]; exact nz
  obtain ⟨δ,hd,near⟩ := Metric.mem_nhds_iff.mp (inter_mem hu u)
  let r (s) := B.height s / w z k
  have lim : Tendsto r (𝓝 (p k)) (𝓝 0) := by
    simpa only [zero,zero_div] using (B.continuous.tendsto (p k)).div_const (w z k)
  have joint : ∀ᶠ s in 𝓝 (p k), ∀ b, K.curve s ∈ A.P →
      ∃ y, dist y (p b) < δ ∧ K.curve y ∈ A.P ∧ (b = i ∨ b = j → y = p b) ∧
        (b = k → y = s) ∧ B.height y = r s * w z b := by
    refine eventually_all.mpr fun b => ?_
    by_cases bk : b = k
    · subst b
      filter_upwards [Metric.ball_mem_nhds (p k) hd] with s ds ins
      exact ⟨s,ds,ins,fun e => (e.elim ki kj).elim,fun _ => rfl,(div_mul_cancel₀ _ hk).symm⟩
    by_cases fixed : b = i ∨ b = j
    · have hz : w z b = 0 := (Function.update_of_ne bk ..).trans
        (fixed.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ hj))
      exact Eventually.of_forall fun s _ =>
        ⟨p b,by simpa,plane b,fun _ => rfl,fun e => (bk e).elim,by rw [zero,hz,mul_zero]⟩
    have both := ac b bk (fun e => fixed (.inl e)) (fun e => fixed (.inr e))
    filter_upwards [lim.eventually (B.small_values both _ (Metric.ball_mem_nhds (p b) hd) (w z b))]
      with s hit _
    obtain ⟨y,dist,hp,eq⟩ := hit
    exact ⟨y,dist,hp,fun e => (fixed e).elim,fun e => (bk e).elim,eq⟩
  filter_upwards [joint] with s all ins ns
  choose v dv mv same fixedk hit using fun b => all b ins
  have rn : r s ≠ 0 := div_ne_zero (sub_ne_zero.mpr ns) hk
  obtain ⟨vu,vu'⟩ := near (show v ∈ Metric.ball p δ from (dist_pi_lt_iff hd).mpr dv)
  refine ⟨r s,v,rn,vu,same i (.inl rfl),same j (.inr rfl),fixedk k rfl,mv,?_⟩
  have eq : (fun b => scale B.F B.d n (r s)⁻¹ (K.curve (v b))) = W (z,v) := by
    funext b
    change K.curve (v b) + (((r s)⁻¹ - 1) * B.height (v b)) • n =
      K.curve (v b) + (w z b - B.height (v b)) • n
    rw [hit,sub_mul,one_mul,inv_mul_cancel_left₀ rn]
  rw [eq]
  exact su ⟨dz,vu'⟩

end
end Tame.Ray.Box.ScaleArray.Cluster.Lateral

end
