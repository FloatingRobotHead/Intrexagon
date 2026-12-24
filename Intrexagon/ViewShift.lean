module

public import Intrexagon.ViewerChords
public import Intrexagon.ChordSlope
public import Intrexagon.DirectionClosure

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord
noncomputable section

variable {J : Camera} {K : Knot} {p q i δ : ℝ} {v : Space}

def drift (J : Camera) (K : Knot) (p q i : ℝ) (v : Space) : Pt :=
  (alt J K q i * (J.L v * (proj J K p i).1 - J.X v),
   alt J K q i * (J.L v * (proj J K p i).2 - J.Y v))

private theorem row_move (F : Space →L[ℝ] ℝ)
    (hp : front J K p i) (hq : front J K q i)
    (e : K.curve q - K.curve p = δ • v) :
    alt J K q i * F (ray K q i) = alt J K p i * F (ray K p i) +
      δ * (alt J K q i * (J.L v * (alt J K p i * F (ray K p i)) - F v)) := by
  have y : ray K q i = ray K p i - δ • v := by rw [← e]; unfold ray; abel
  have r : alt J K q i * J.L (ray K q i) = 1 := inv_mul_cancel₀ (ne_of_gt hq)
  have l : alt J K p i * J.L (ray K p i) = 1 := inv_mul_cancel₀ (ne_of_gt hp)
  rw [y,map_sub,map_smul,smul_eq_mul] at r ⊢
  linear_combination (alt J K p i * F (ray K p i)) * r -
    (alt J K q i * F (ray K p i)) * l

theorem proj_move (hp : front J K p i) (hq : front J K q i)
    (e : K.curve q - K.curve p = δ • v) :
    proj J K q i = proj J K p i + δ • drift J K p q i v :=
  Prod.ext (row_move J.X hp hq e) (row_move J.Y hp hq e)

theorem drift_lim {ι : Type} {l : Filter ι} {u w : ι → ℝ} {G : ι → Space}
    (h : front J K p i) (cu : Tendsto u l (𝓝 p)) (cw : Tendsto w l (𝓝 i))
    (cg : Tendsto G l (𝓝 v)) :
    Tendsto (fun j => drift J K p (u j) (w j) (G j) ) l (𝓝 (drift J K p p i v)) := by
  have z := (h.near cu cw).2.1
  have a := (h.near tendsto_const_nhds cw).2.2
  have b := (J.L.continuous.tendsto v).comp cg
  exact (z.mul ((b.mul a.fst_nhds).sub ((J.X.continuous.tendsto v).comp cg))).prodMk_nhds
    (z.mul ((b.mul a.snd_nhds).sub ((J.Y.continuous.tendsto v).comp cg)))

abbrev Marks := ℝ × ℝ

structure Lifts (J : Camera) (K : Knot) (p : ℝ) (D : Set Marks)
    (f : Marks → ℝ) (g : ℝ → ℝ) : Prop where
  live : ∀ w ∈ D, front J K p w.1 ∧ front J K p w.2
  first : ∀ w ∈ D, proj J K p w.1 = (f w,g (f w))
  second : ∀ w ∈ D, proj J K p w.2 = (f w,g (f w))
  heights : ∀ w ∈ D, alt J K p w.1 ≠ alt J K p w.2

def ConeBound (J : Camera) (K : Knot) (p M : ℝ) (i j : ℝ) :=
  (proj J K p i).2 - (proj J K p j).2 ≤ M * |(proj J K p i).1 - (proj J K p j).1|

variable {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y} {D : Set Marks}
  {g : ℝ → ℝ} {f : Marks → ℝ} {M : ℝ} {x : Marks}

theorem Lifts.shift (h : Lifts J K (ξ r) D f g) (mx : x ∈ D)
    (c : Continuous ξ) (s : Secant (K.curve ∘ ξ) r v)
    (keep : ∀ᶠ q in 𝓝 r, ∀ a ∈ D, ∀ b ∈ D, ConeBound J K (ξ q) M a.1 b.2) :
    let d := alt J K (ξ r) x.1 - alt J K (ξ r) x.2
    Shift D f g x (d * (J.L v * f x - J.X v)) (d * (J.L v * g (f x) - J.Y v)) := by
  obtain ⟨q,δ,W,cq,cd,cw,e⟩ := s
  let l := atMark D x
  have n : Tendsto (fun z : Test Marks => z.1) l atTop := tendsto_fst
  have i : Tendsto (fun z : Test Marks => z.2.1) l (𝓝[D] x) := tendsto_fst.comp tendsto_snd
  have j : Tendsto (fun z : Test Marks => z.2.2) l (𝓝[D] x) := tendsto_snd.comp tendsto_snd
  obtain ⟨ci,mi⟩ := tendsto_nhdsWithin_iff.mp i
  obtain ⟨cj,mj⟩ := tendsto_nhdsWithin_iff.mp j
  have cv : Tendsto (fun z : Test Marks => ξ (q z.1)) l (𝓝 (ξ r)) :=
    ((c.tendsto r).comp cq).comp n
  let G (z : Test Marks) := drift J K (ξ r) (ξ (q z.1)) z.2.1.1 (W z.1) -
    drift J K (ξ r) (ξ (q z.1)) z.2.2.2 (W z.1)
  have hi := (h.live x mx).1
  have hj := (h.live x mx).2
  have cg := (drift_lim hi cv ci.fst_nhds (cw.comp n)).sub
    (drift_lim hj cv cj.snd_nhds (cw.comp n))
  have zlim : Tendsto G l (𝓝
      ((alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * f x - J.X v),
       (alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * g (f x) - J.Y v))) := by
    have eq : drift J K (ξ r) (ξ r) x.1 v - drift J K (ξ r) (ξ r) x.2 v =
        ((alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * f x - J.X v),
         (alt J K (ξ r) x.1 - alt J K (ξ r) x.2) * (J.L v * g (f x) - J.Y v)) := by
      simp only [drift,h.first _ mx,h.second _ mx,Prod.mk_sub_mk,sub_mul]
    rw [← eq]
    exact cg
  refine ⟨M,δ,_,_,cd,Eventually.of_forall fun n => (e n).1,zlim.fst_nhds,zlim.snd_nhds,?_⟩
  filter_upwards [mi,mj,(hi.near cv ci.fst_nhds).1,(hj.near cv cj.snd_nhds).1,
    (cq.comp n).eventually keep] with z ma mb u w k
  have b := k _ ma _ mb
  have step : K.curve (ξ (q z.1)) - K.curve (ξ r) = δ z.1 • W z.1 := (e z.1).2
  have eq : proj J K (ξ (q z.1)) z.2.1.1 - proj J K (ξ (q z.1)) z.2.2.2 =
      ((f z.2.1,g (f z.2.1)) - (f z.2.2,g (f z.2.2))) + δ z.1 • G z := by
    rw [proj_move (h.live _ ma).1 u step,proj_move (h.live _ mb).2 w step,
      h.first _ ma,h.second _ mb]
    unfold G
    rw [smul_sub]
    abel
  change (proj J K (ξ (q z.1)) z.2.1.1 - proj J K (ξ (q z.1)) z.2.2.2).2 ≤
    M * |(proj J K (ξ (q z.1)) z.2.1.1 - proj J K (ξ (q z.1)) z.2.2.2).1| at b
  rw [eq] at b
  exact b

theorem Lifts.opposed (h : Lifts J K (ξ r) D f g)
    (c : Continuous ξ) (s : TwoSecants (K.curve ∘ ξ) r) (a : Support.Faithful J)
    (keep : ∀ᶠ q in 𝓝 r, ∀ i ∈ D, ∀ j ∈ D, ConeBound J K (ξ q) M i.1 j.2) :
    ∃ A B C, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧ Opposed D f g A B C := by
  obtain ⟨v,nv,u,w⟩ := s
  refine ⟨J.X v,J.Y v,J.L v,?_,?_⟩
  · by_contra! z
    exact nv (a v z.2.2 z.1 z.2.1)
  intro x m
  refine ⟨_,sub_ne_zero.mpr (h.heights x m),h.shift m c u keep,?_⟩
  have neg := h.shift m c w keep
  simp only [map_neg,neg_mul,sub_neg_eq_add] at neg
  convert neg using 1 <;> ring

end
end Tame.Graph

end
