module

public import Tame.Realization
public import OrderedHex

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Filter Topology
noncomputable section

namespace Arc

theorem realize {K : Knot} {w z s t u v : ℝ}
    (ord : (w < z ∧ z < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w+1) ∨
      (v < u ∧ u < t ∧ t < s ∧ s < z ∧ z < w ∧ w < v+1))
    (H : Space →ₗ[ℝ] ℝ) (d : ℝ) (n : Space) (hn : H n = 1)
    (hw : H (K.curve w) = d) (hz : H (K.curve z) = d) (hs : H (K.curve s) = d)
    (ht : H (K.curve t) = d) (hu : H (K.curve u) = d) (hv : H (K.curve v) = d)
    (pw : ∃ᶠ x in 𝓝 w, d < H (K.curve x)) (pu : ∃ᶠ x in 𝓝 u, d < H (K.curve x))
    (nv : ∃ᶠ x in 𝓝 v, H (K.curve x) < d) {a b : ℝ} (pa : 0 < a) (nb : b < 0)
    (hex : Minor.Certified ![K.curve u + a • n,K.curve t,K.curve s,K.curve z,
      K.curve w + n,K.curve v + b • n]) : Minor.HasCertificate K := by
  let τ := ![u,t,s,z,w,v]
  let h := ![a,0,0,0,1,b]
  let p := fun i => K.curve (τ i) + h i • n
  let P := ![K.curve u + a • n,K.curve t,K.curve s,K.curve z,K.curve w + n,K.curve v + b • n]
  have fixed {t} (ht : H (K.curve t) = d) :
      K.curve t + (0:ℝ) • n = K.curve t ∧ H (K.curve t) = d ∧
      ((0:ℝ) ≠ 0 → ∃ᶠ x in 𝓝 t, 0 < (H (K.curve x) - d) * (0:ℝ)) :=
    ⟨by simp,ht,fun h => (h rfl).elim⟩
  have data : ∀ i, p i = P i ∧ H (K.curve (τ i)) = d ∧
      (h i ≠ 0 → ∃ᶠ x in 𝓝 (τ i), 0 < (H (K.curve x) - d) * h i) := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨⟨rfl,hu,fun _ => pu.mono fun _ lt => mul_pos (sub_pos.mpr lt) pa⟩,
      fixed ht,fixed hs,fixed hz,
      ⟨congrArg (K.curve w + ·) (one_smul ℝ n),hw,fun _ =>
        pw.mono fun _ lt => mul_pos (sub_pos.mpr lt) one_pos⟩,
      rfl,hv,fun _ => nv.mono fun _ lt => mul_pos_of_neg_of_neg (sub_neg.mpr lt) nb⟩
  have lifted : Minor.Certified p := by
    rw [show p = P from funext fun i => (data i).1]
    exact hex
  have use_order (φ : Fin 6 → Fin 6) (asc : StrictMono (τ ∘ φ))
      (len : τ (φ 5) < τ (φ 0) + 1) (knot : Minor.Certified (p ∘ φ)) :
      Minor.HasCertificate K :=
    Realization.realize_lift K (τ ∘ φ) asc len H d n hn (fun i => (data (φ i)).2.1) (h ∘ φ)
      (fun i => (data (φ i)).2.2) knot
  rcases ord with ⟨wz,zs,st,tu,uv,vw⟩ | ⟨vu,ut,ts,sz,zw,wv⟩
  · exact use_order (fun i => -i+4) (six_increasing wz zs st tu uv) vw (lifted.rotate 4).reverse
  · exact use_order (fun i => i+5) (six_increasing vu ut ts sz zw) wv (lifted.rotate 5)

end Arc
end
end Tame

end
