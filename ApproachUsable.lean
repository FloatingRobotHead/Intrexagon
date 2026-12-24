module

public import ApproachEarly
public import JAxis

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Set Filter Topology Triangle ScaleArray.Sweep
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L}
    {E : PlaneEquation A.P} {rev : Bool} {P : Space} {p : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {r : Limit p rev μ z} {v : ℕ → Fin 6 → ℝ} {u : Fin 6 → ℝ}
    {l X : Space →ₗ[ℝ] ℝ} {b : ℕ → ℝ}

theorem Coherent.paired_exit {G : ℕ → Space} {T d : ℝ} (c : Coherent A E rev P r v u) (mix : MixedEnds A E rev)
    (no : ¬ Minor.HasCertificate K)
    (hl : 0 < l (longitudinal r.A r.W r.Z p))
    (ax : X (longitudinal r.A r.W r.Z p) = 0)
    (hd : 0 < X (transverse r.W r.Z rev))
    (avoids : ∀ᶠ i in atTop, (z (r.φ i)).V ∉ A.J)
    (cross : ∀ i, K.curve (b i) = G i ∧ G i ∈ A.P ∧
      (Access K E (-1) (z (r.φ i)).V ∨ Access K E 1 (G i)) ∧
      (if rev then u 3 < b i ∧ b i < u 5 else u 5 < b i ∧ b i < u 3))
    (lo : 0 < d) (hT : l (K.curve (u 1)-P) < T)
    (cv : Tendsto (fun i => l ((z (r.φ i)).V-P)) atTop (𝓝 (l (K.curve (u 1)-P))))
    (ct : Tendsto (fun i => l (G i-P)) atTop (𝓝 T))
    (cr : Tendsto (fun i => slope l X P (G i)) atTop (𝓝 0))
    (rat : ∀ i, 0 < slope l X P (G i) ∧
      slope l X P (z (r.φ i)).V / slope l X P (G i) ∈ Ioo d 1) :
    Minor.HasCertificate K := by
  obtain ⟨w,g,interval,contact⟩ := c.axis_contact hl ax hd
  obtain ⟨zero,_,high,_⟩ := c.stations hl ax
  have inside (f) (hf : f ∈ uIcc w g) : K.curve f ∈ A.J :=
    c.rear.inside ⟨f,interval hf,rfl⟩
  have e₅ := c.contacts.2.2.2
  have first : K.curve (u 1) ∈ A.P :=
    (listed_closed A.pin.listed).mem_of_tendsto
      ((K.continuous.tendsto _).comp (tendsto_pi_nhds.mp c.cv 1)) (Eventually.of_forall fun i => by
        change K.curve (v i 1) ∈ A.P
        rw [c.q]; exact (c.on _).1)
  let V := l (K.curve (u 1)-P)
  have axis : AxisContact K.curve l X P w g V :=
    ⟨contact.1,fun f hf e => (contact.2 f hf e).trans high⟩
  have across := axis.cuts (y := fun t => t) K.continuous (tendsto_id (x := 𝓝 V))
    (tendsto_const_nhds (x := (0:ℝ))) ct cr hT
  have slices := ratio_slice_eventually high hT lo cv ct
    (q := fun i => slope l X P (z (r.φ i)).V) (r := fun i => slope l X P (G i)) rat
  obtain ⟨y,⟨⟨pos,ly⟩,late⟩,cuts⟩ :=
    (slices.and (across.filter_mono nhdsWithin_le_nhds)).exists
  have after := c.eventually_after mix no hl ax hd avoids.frequently
  obtain ⟨i,⟨hy,ht,slice⟩,⟨f,hf,cut⟩,past,out,ord⟩ := (late.and (cuts.and (after.and
    (avoids.and c.positions)))).exists
  obtain ⟨eg,mg,signs,between⟩ := cross i
  rw [← eg,← c.q i] at signs
  have position := c.insert_rear c.wrap past ord.2.1 between f (interval hf)
  have sg := mix.signed_five position (inside f hf) first
    ((c.q i).symm ▸ (c.on _).1) (eg.symm ▸ mg) (e₅.symm ▸ c.planeP)
    (e₅.symm ▸ c.pos) (Or.inr ((c.q i).symm ▸ out)) signs
  have hv := pos.trans hy
  rw [← eg] at cut ht slice
  rw [← c.q i] at hy hv ht slice
  exact sg.trefoil (L := l) (X := X) (u := y / V) (y := y) (z := 0) e₅
    ⟨div_pos pos high,(div_lt_one high).mpr ly⟩ (div_mul_cancel₀ _ high.ne')
    (by rw [zero,mul_zero]) cut hy hv ht slice

end
end Tame.Ray.Box.Mixed.Sweep

end
