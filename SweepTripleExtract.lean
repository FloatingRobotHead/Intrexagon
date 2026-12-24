module

public import SweepTripleFit
public import SweepTripleStraight

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ScaleArray.Sweep
open Set Filter Topology
noncomputable section

structure Triple where
  A : Space
  W : Space
  Z : Space
  P : Space
  V : Space
  G : Space
  a : ℝ
  v : ℝ
  g : ℝ

def Triple.U (z : Triple) (p : ℝ) := longitudinal z.A z.W z.Z p
def Triple.T (z : Triple) (b : Bool) := transverse z.W z.Z b

structure Valid (p : ℝ) (b : Bool) (d m u μ : ℝ) (z : Triple) : Prop where
  axis : d ≤ ‖z.U p‖
  start : 1 + m ≤ z.a
  left : z.a + m ≤ z.v
  right : z.v + m ≤ z.g
  last : z.g ≤ u
  approx : Approximates z.A (z.U p) (z.T b) z.P z.V z.G μ z.a z.v z.g

structure Limit (p : ℝ) (b : Bool) (μ : ℕ → ℝ) (z : ℕ → Triple) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  A : Space
  W : Space
  Z : Space
  a : ℝ
  v : ℝ
  g : ℝ
  ca : Tendsto (fun i => (z (φ i)).A) atTop (𝓝 A)
  cw : Tendsto (fun i => (z (φ i)).W) atTop (𝓝 W)
  cz : Tendsto (fun i => (z (φ i)).Z) atTop (𝓝 Z)
  nonzero : longitudinal A W Z p ≠ 0
  order : 1 < a ∧ a < v ∧ v < g
  tracks : Converges (fun i => (z (φ i)).A) (fun i => (z (φ i)).U p) (fun i => (z (φ i)).T b)
    (fun i => (z (φ i)).P) (fun i => (z (φ i)).V) (fun i => (z (φ i)).G)
    (μ ∘ φ) (fun i => (z (φ i)).a) (fun i => (z (φ i)).v) (fun i => (z (φ i)).g)
    A (longitudinal A W Z p) (transverse W Z b) a v g

theorem extract {K : Knot} {p : ℝ} {b : Bool} {d m u : ℝ} {μ : ℕ → ℝ} {z : ℕ → Triple}
    {s : ℕ → Fin 6 → ℝ} (hd : 0 < d) (hm : 0 < m)
    (pos : ∀ i, 0 < μ i) (small : Tendsto μ atTop (𝓝 0))
    (h : ∀ i, Valid p b d m u (μ i) (z i))
    (bounds : ∀ i j, s i j ∈ Icc (0:ℝ) 2)
    (anchor : ∀ i, K.curve (s i 0) = (z i).A)
    (rear : ∀ i, K.curve (s i 2) = if b then (z i).W else (z i).Z)
    (tip : ∀ i, K.curve (s i 3) = if b then (z i).Z else (z i).W) :
    ∃ (r : Limit p b μ z) (y : Fin 6 → ℝ), Tendsto (s ∘ r.φ) atTop (𝓝 y) ∧
      K.curve (y 0) = r.A ∧
      ((K.curve (y 2) = r.W ∧ K.curve (y 3) = r.Z) ∨
        (K.curve (y 2) = r.Z ∧ K.curve (y 3) = r.W)) := by
  let B := Icc (0 : Fin 6 → ℝ) (fun _ => 2) ×ˢ Icc (1:ℝ) u ×ˢ Icc (1:ℝ) u ×ˢ Icc (1:ℝ) u
  have cmp : IsCompact B := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let f (i : ℕ) := (s i,(z i).a,(z i).v,(z i).g)
  have step {x y : ℝ} (h : x + m ≤ y) : x < y := (lt_add_of_pos_right _ hm).trans_le h
  have mem (i) : f i ∈ B := by
    have hi := h i
    have low := (step hi.start).le
    have middle := low.trans (step hi.left).le
    have high := (step hi.right).le.trans hi.last
    exact ⟨⟨fun j => (bounds i j).1,fun j => (bounds i j).2⟩,
      ⟨low,(step hi.left).le.trans high⟩,⟨middle,high⟩,⟨middle.trans (step hi.right).le,hi.last⟩⟩
  obtain ⟨⟨y,a,v,g⟩,_,φ,mono,cv⟩ := cmp.tendsto_subseq (x := f) mem
  have sy : Tendsto (s ∘ φ) atTop (𝓝 y) := cv.fst_nhds
  have contact (j : Fin 6) :
      Tendsto (fun i => K.curve (s (φ i) j)) atTop (𝓝 (K.curve (y j))) :=
    (K.continuous.tendsto _).comp (tendsto_pi_nhds.mp sy j)
  let A := K.curve (y 0)
  let W := K.curve (y (if b then 2 else 3))
  let Z := K.curve (y (if b then 3 else 2))
  have ca : Tendsto (fun i => (z (φ i)).A) atTop (𝓝 A) := (contact 0).congr fun _ => anchor _
  have cw : Tendsto (fun i => (z (φ i)).W) atTop (𝓝 W) := by
    cases b
    · exact (contact 3).congr fun _ => tip _
    · exact (contact 2).congr fun _ => rear _
  have cz : Tendsto (fun i => (z (φ i)).Z) atTop (𝓝 Z) := by
    cases b
    · exact (contact 2).congr fun _ => rear _
    · exact (contact 3).congr fun _ => tip _
  have sa : Tendsto (fun i => (z (φ i)).a) atTop (𝓝 a) := cv.snd_nhds.fst_nhds
  have sv : Tendsto (fun i => (z (φ i)).v) atTop (𝓝 v) := cv.snd_nhds.snd_nhds.fst_nhds
  have sg : Tendsto (fun i => (z (φ i)).g) atTop (𝓝 g) := cv.snd_nhds.snd_nhds.snd_nhds
  have cp : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
  have cu : Tendsto (fun i => (z (φ i)).U p) atTop (𝓝 (longitudinal A W Z p)) :=
    ((((tendsto_const_nhds (x := (1:ℝ))).sub cp).smul cw).add (cp.smul cz)).sub ca
  have ct : Tendsto (fun i => (z (φ i)).T b) atTop (𝓝 (transverse W Z b)) := by
    cases b
    · exact (cz.sub cw).neg
    · exact cz.sub cw
  have ne := norm_pos_iff.mp (hd.trans_le (ge_of_tendsto' cu.norm (fun i => (h (φ i)).axis)))
  have start : 1+m ≤ a := ge_of_tendsto' sa fun i => (h (φ i)).start
  have left := le_of_tendsto_of_tendsto' (sa.add_const m) sv (fun i => (h (φ i)).left)
  have right := le_of_tendsto_of_tendsto' (sv.add_const m) sg (fun i => (h (φ i)).right)
  refine ⟨⟨φ,mono,A,W,Z,a,v,g,ca,cw,cz,ne,⟨step start,step left,step right⟩,
    ⟨fun i => (h (φ i)).approx,fun i => pos (φ i),small.comp mono.tendsto_atTop,
      ca,cu,ct,sa,sv,sg⟩⟩,y,sy,rfl,?_⟩
  cases b
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

end
end Tame.Ray.Box.ScaleArray.Sweep

end
