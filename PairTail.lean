module

public import SweepFlatSample
public import SweepReciprocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Mixed.Sweep
open Filter Topology Set ScaleArray.Sweep Triangle
noncomputable section
variable {K : Knot} {L : Set (Set Space)} {A : ScaleArray K L} {m : ℕ}
    {E : PlaneEquation A.P} {z : ℕ → Triple} {rev : Bool} {P : Space}
    {v : ℕ → Fin 6 → ℝ} {x y t : ℝ}

structure RowLifts (A : ScaleArray K L) (E : PlaneEquation A.P) (m : ℕ)
    (rev : Bool) (z : ℕ → Triple) (P : Space) (v : ℕ → Fin 6 → ℝ) : Prop where
  fixed : ∀ n, (z n).P = P
  planeP : P ∈ A.P
  on : ∀ n, (z n).V ∈ A.P ∧ (z n).G ∈ A.P
  pos : Access K E 1 P
  danger : ∀ n, Access K E (-1) (z n).V ∨ Access K E 1 (z n).G
  data : ∀ n, Lifted A m rev P (v n)
  a : ∀ n, K.curve (v n 0) = (z n).A
  q : ∀ n, K.curve (v n 1) = (z n).V
  w : ∀ n, K.curve (v n 2) = if rev then (z n).W else (z n).Z
  z' : ∀ n, K.curve (v n 3) = if rev then (z n).Z else (z n).W
  g : ∀ n, K.curve (v n 4) = (z n).G
  clear : ∀ (w : ℕ → Fin 6 → ℝ) (u : Fin 6 → ℝ), Tendsto w atTop (𝓝 u) →
    (∀ n, Lifted A m rev P (w n)) →
      ∀ Y ∈ segment ℝ (K.curve (u 2)) (K.curve (u 3)),
      ∀ F ∈ K.curve '' uIcc (u 2) (u 3), P ∉ segment ℝ Y F

theorem rows (h : Persistent A E rev x y t) :
    ∀ᶠ m in atTop, ∀ (k : ℕ → ℕ) (p z : ∀ n, (A.test m n (k n)).S),
      (∀ n, Alternating A E rev t y (p n) (z n)) →
      ∃ v, RowLifts A E m rev (fun n => reading A rev (p n) (z n)) (point K rev t) v := by
  have off : K.curve (orientTime rev t) ∉ A.J :=
    (h.arm.outside t h.interior).2
  filter_upwards [A.rear_diagonal off] with m clear k p z sample
  let Z : ℕ → Triple := fun n => reading A rev (p n) (z n)
  have fixed (i) : (Z i).P = point K rev t := (sample i).fixed
  choose v data ha hv hw hz hg using fun n => (sample n).lifted h
  refine ⟨v,fixed,?_,?_,?_,?_,data,ha,hv,hw,hz,hg,?_⟩
  · rw [←fixed 0]
    exact (A.hits_on rev ⟨p 0,(sample 0).first,rfl⟩ E).2
  · exact fun i => ⟨(A.hits_on (!rev) ⟨z i,(sample i).last,rfl⟩ E).2,
      (A.hits_on rev ⟨z i,(sample i).last,rfl⟩ E).2⟩
  · rw [←fixed 0]
    exact (access_hit rev (p 0)).mpr (sample 0).positive
  · exact fun i => (sample i).single.imp And.left And.left
  exact fun w u cv d => clear w u cv (fun i => (d i).bounds) (fun i => (d i).arc)
    (fun i => (d i).growth)

theorem RowLifts.extract (h : RowLifts A E m rev z P v) {k : ℕ → ℕ} {d : ℝ}
    (hd : 0 < d) (mk : StrictMono k)
    (valid : ∀ n, Valid (A.p m) rev d A.margin A.upper (A.μ m n) (z n)) :
    ∃ (r : Limit (A.p m) rev (A.μ m ∘ k) (z ∘ k)) (u : Fin 6 → ℝ),
      Coherent A E rev P r (v ∘ k ∘ r.φ) u := by
  obtain ⟨r,u,cv,ea,rear⟩ := ScaleArray.Sweep.extract (K := K) (z := z ∘ k)
    (s := v ∘ k) (p := A.p m) (b := rev) hd A.margin_pos
    (fun i => (A.sizes m (k i)).2.2.1) ((A.μ_zero m).comp mk.tendsto_atTop)
    (fun i => valid (k i)) (fun i => (h.data (k i)).bounds)
    (fun i => h.a _) (fun i => h.w _) (fun i => h.z' _)
  let w := v ∘ k ∘ r.φ
  have data (i) : Lifted A m rev P (w i) := h.data _
  have exclude := h.clear w u cv data
  obtain ⟨hp,hs,_⟩ := A.sizes m 0
  have small : A.p m < 1 := hs.trans (by norm_num)
  have anchors (i) : (z (k i)).A ∈ A.I := (h.a _ ▸ (h.data (k i)).first)
  have ct (i : Fin 6) : Tendsto (fun n => K.curve (w n i)) atTop (𝓝 (K.curve (u i))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp cv i)
  have ev := tendsto_nhds_unique (ct 1) (r.tracks.middle_hit.congr (fun i => (h.q _).symm))
  have eg := tendsto_nhds_unique (ct 4) (r.tracks.last_hit.congr (fun i => (h.g _).symm))
  have et := tendsto_nhds_unique (ct 5) (tendsto_const_nhds.congr fun i => (data i).last.symm)
  refine ⟨r,u,hp,small,fun i => h.fixed _,h.planeP,anchors,fun i => h.on _,h.pos,
    fun i => h.danger _,cv,fun i => (data i).ord,fun i => h.a _,fun i => h.q _,
    fun i => h.g _,fun i => (data i).last,⟨ea,ev,eg,et⟩,?_⟩
  exact rear_of_lifts r hp small (fun i => h.fixed _) cv data rear ev eg exclude

def StraightRows (A : ScaleArray K L) (E : PlaneEquation A.P) (m : ℕ) (rev : Bool)
    (z : ℕ → Triple) (P : Space) (v : ℕ → Fin 6 → ℝ) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k →
    ∃ (r : Limit (A.p m) rev (A.μ m ∘ k) (z ∘ k)) (u : Fin 6 → ℝ),
      Coherent A E rev P r (v ∘ k ∘ r.φ) u ∧
      transverse r.W r.Z rev ∉ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)} ∧
      ∀ᶠ i in atTop, P - (z (k (r.φ i))).A ∈ Submodule.span ℝ {longitudinal r.A r.W r.Z (A.p m)}

end
end Tame.Ray.Box.Mixed.Sweep

end
