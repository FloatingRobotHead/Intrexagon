module

public import FiveSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Filter Topology Triangle
noncomputable section

def fiveProjection (i j : Fin 6) (b : Fin 6) : Fin 6 :=
  if b = 0 ∧ (i = 1 ∨ j = 1) then 1 else b

private theorem select_projection (i j : Fin 6) (rev : Bool)
    (ij : i < j) (ne : ¬(i = 1 ∧ j = 4)) :
    fiveProjection i j (fiveIdx rev (slot (readLabel rev i))) = modelToCyclic i ∧
    fiveProjection i j (fiveIdx rev (slot (readLabel rev j))) = modelToCyclic j := by
  revert ne ij rev j i
  decide

namespace ScaleArray.Cluster
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m n : ℕ}
    {E : PlaneEquation A.P} {a other : ℝ} (c : A.Cluster m n E a other)

def actualFive (rev : Bool) (k : ℕ) :=
  fiveTimes (A.clock6 (c.z (c.φ k)) ∘ fiveProjection c.i c.j) rev

theorem actual_conv (rev : Bool) :
    Tendsto (c.actualFive rev) atTop (𝓝 (fiveTimes c.t rev)) := by
  have lim : Tendsto (fun k => A.clock6 (c.z (c.φ k)) ∘ fiveProjection c.i c.j)
      atTop (𝓝 c.t) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have e : c.t (fiveProjection c.i c.j i) = c.t i := by
      unfold fiveProjection
      split
      · next h => rw [h.1,c.collapse]
      · rfl
    exact e ▸ c.time_limit (fiveProjection c.i c.j i)
  exact ((fiveTimes_continuous rev).tendsto c.t).comp lim

theorem actual_plane (F : PlaneEquation A.P) (rev : Bool) (k : ℕ) (b : Fin 5) :
    F.H (K.curve (c.actualFive rev k b)) = F.d := by
  unfold actualFive
  rw [curve_fiveTimes]
  have on := ((A.pin.universal _ F).1 (c.z (c.φ k)) (c.signed k).1).1
    (fiveProjection c.i c.j (fiveIdx rev b))
  rw [F.plane] at on
  exact on

def Selected (rev : Bool) (k : ℕ) : Prop :=
  let q := c.actualFive rev k
  let t := A.clock6 (c.z (c.φ k))
  ∀ b, b = c.i ∨ b = c.j →
    q (slot (readLabel rev b)) = t (modelToCyclic b) ∨
      q (slot (readLabel rev b)) = t (modelToCyclic b) + 1

theorem selected (ht : c.lateTrim) (rev : Bool) (k : ℕ) : c.Selected rev k := by
  obtain ⟨l,r⟩ := select_projection c.i c.j rev c.limiting_signs.1 (c.allowed_pairs ht).1
  unfold Selected
  intro q t b hb
  have e : fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b))) = modelToCyclic b :=
    hb.elim (fun h => h.symm ▸ l) (fun h => h.symm ▸ r)
  change t (fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b)))) +
    (if rev ∧ slot (readLabel rev b) = 0 then 1 else 0) = _ ∨
    t (fiveProjection c.i c.j (fiveIdx rev (slot (readLabel rev b)))) +
    (if rev ∧ slot (readLabel rev b) = 0 then 1 else 0) = _
  rw [e]; split <;> simp

theorem selected_curve (ht : c.lateTrim) (rev : Bool) (k : ℕ)
    {b : Fin 6} (hb : b = c.i ∨ b = c.j) :
    K.curve (c.actualFive rev k (slot (readLabel rev b))) =
      K.curve (A.clock6 (c.z (c.φ k)) (modelToCyclic b)) := by
  rcases c.selected ht rev k b hb with eq|eq
  · rw [eq]
  · rw [eq,K.periodic]

def ActualSigns (rev : Bool) (k : ℕ) : Prop :=
  let q := c.actualFive rev k
  (∃ᶠ x in 𝓝 (q (slot (readLabel rev c.i))),
      0 < (a * Model.orient c.i) * (E.H (K.curve x) - E.d)) ∧
    (∃ᶠ x in 𝓝 (q (slot (readLabel rev c.j))),
      0 < (other * Model.orient c.j) * (E.H (K.curve x) - E.d))

theorem actual_signs (ht : c.lateTrim) (rev : Bool) (k : ℕ) : c.ActualSigns rev k := by
  obtain ⟨_,_,si,sj⟩ := c.signed k
  exact ⟨actual_side E (c.selected ht rev k _ (.inl rfl)) si,
    actual_side E (c.selected ht rev k _ (.inr rfl)) sj⟩

theorem actual_interiors (ht : c.lateTrim) (rev : Bool) :
    ∀ᶠ k in atTop, ∀ b, b ≠ slot (readLabel rev c.i) → b ≠ slot (readLabel rev c.j) →
      c.actualFive rev k b ∈ interior (K.curve ⁻¹' A.P) := by
  filter_upwards [(c.actual_conv rev).eventually (fiveOrder c.order rev).stable] with k ord b bi bj
  let u := fiveProjection c.i c.j (fiveIdx rev b)
  have eq : K.curve (c.actualFive rev k b) = K.curve (A.clock6 (c.z (c.φ k)) u) :=
    curve_fiveTimes _ _ _ _
  have ui : u ≠ modelToCyclic c.i := by
    intro e
    apply bi
    apply ord.injective K
    simp only [Function.comp_apply,eq,c.selected_curve ht rev k (.inl rfl),e]
  have uj : u ≠ modelToCyclic c.j := by
    intro e
    apply bj
    apply ord.injective K
    simp only [Function.comp_apply,eq,c.selected_curve ht rev k (.inr rfl),e]
  exact c.other_interior k u ui uj eq

end ScaleArray.Cluster
end
end Tame.Ray.Box

end
