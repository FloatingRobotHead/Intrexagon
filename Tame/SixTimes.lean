module

public import Tame.ColorPair
public import Tame.RecordCases
public import Tame.SupportColumns
public import Tame.FrameImage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Split
open Tame.Model Tame.Lift Set Box
noncomputable section
variable {τ w : ℝ} {K : Knot}

def six (z : Base τ) (a b h j : Time) : Fin 6 → ℝ :=
  ![z.1.val, z.1.val + h.val, z.1.val + a.val, z.1.val + z.2.val,
    z.1.val + z.2.val + j.val, z.1.val + b.val]

theorem six_order {z : Base τ} {a b h j : Time} {σ : ℝ}
    (hs : 0 < σ) (gaps : Gaps z a b σ)
    (ph : 0 < h.val) (pj : 0 < j.val)
    (ha : h.val < a.val) (jb : z.2.val + j.val < b.val) :
    StrictMono (six z a b h j) ∧ six z a b h j 5 < six z a b h j 0 + 1 := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,add_lt_add_right (sub_pos.mp (hs.trans_le gaps.2.2.2)) _⟩
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨lt_add_of_pos_right _ ph,add_lt_add_right ha _,
    add_lt_add_right (sub_pos.mp (hs.trans_le gaps.2.1)) _,lt_add_of_pos_right _ pj,
    (add_assoc ..).trans_lt (add_lt_add_right jb _)⟩

def frameIndex : Fin 4 → Fin 6 := ![0,1,3,4]

theorem frame_at_gaps (K : Knot) (x : FrameBase τ) (a b h j : Time)
    (eh : h.val = gap w x false) (ej : j.val = gap w x true) (i : Fin 4) :
    K.curve (six x.1 a b h j (frameIndex i)) = vertices K w x i := by
  revert i
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨rfl,congrArg (fun t => K.curve (x.1.1.val + t)) eh,rfl,
    congrArg (fun t => K.curve (x.1.1.val+x.1.2.val+t)) ej⟩

theorem six_frame (K : Knot) (hw : 0 < w) (hw' : w < 1/2) (x : FrameBase τ)
    (a b : Time) (i : Fin 4) :
    K.curve (six x.1 a b (offset hw hw' x false) (offset hw hw' x true) (frameIndex i)) =
    vertices K w x i :=
  frame_at_gaps K x a b _ _ rfl rfl i

structure Fit (K : Knot) (t : Fin 6 → ℝ) (p B D' : ℝ) (v d : Point) : Prop where
  order : StrictMono t
  width : t 5 < t 0 + 1
  separated : SeparatedTriples K (K.curve ∘ t)
  beyondRed : 1 < B
  beyondBlue : 1 < D'
  sectors : Sectors (changed p B D' v d)
  red : knotFrame K t p (toSpace v) = K.curve (t 2)
  blue : knotFrame K t p (toSpace d) = K.curve (t 5)

theorem fit_of_samples {z : Base τ} {a b h j κ : Time} {σ c r s p μ : ℝ} {e f : Point}
    (hs : 0 < σ) (gaps : Gaps z a b σ)
    (ph : 0 < h.val) (pj : 0 < j.val)
    (ha : h.val < a.val) (jb : z.2.val + j.val < b.val)
    (sep : SeparatedTriples K (K.curve ∘ six z a b h j))
    (red : sample c (first K z) (travel K (z,h)) (second K z) (tip K z j)
      (1-κ.val) 1 r p μ e = travel K (z,a))
    (blue : sample c (first K z) (travel K (z,h)) (second K z) (tip K z j)
      κ.val (-1) s p μ f = travel K (z,b)) :
    let u := station c (first K z) (travel K (z,h)) (second K z) (1-κ.val) r
    let v := station c (first K z) (travel K (z,h)) (second K z) κ.val s
    1 < u ∧ 1 < v ∧ Sectors (changed p u v (V μ κ.val u + e) (D μ κ.val v + f)) →
    Fit K (six z a b h j) p u v (V μ κ.val u + e) (D μ κ.val v + f) := by
  intro u v good
  obtain ⟨ord,width⟩ := six_order hs gaps ph pj ha jb
  unfold sample at red blue
  rw [model_red] at red
  rw [model_blue] at blue
  exact ⟨ord,width,sep,good.1,good.2.1,good.2.2,red,blue⟩

variable {t : Fin 6 → ℝ} {p u v : ℝ} {X Y : Point}

theorem Fit.alternative (h : Fit K t p u v X Y) :
    Minor.HasCertificate K ∨ OnLine K t ∨ ∃ P ∈ Support.planes K, ∀ i, K.curve (t i) ∈ P := by
  by_cases no : Minor.HasCertificate K
  · exact Or.inl no
  have hu := zero_lt_one.trans h.beyondRed
  have hv := zero_lt_one.trans h.beyondBlue
  obtain ⟨R,eq,_,_⟩ := (hexagon_or_frame_record K t h.order h.width
    (model_certificate hu hv h.sectors) h.red h.blue).resolve_left no
  have sep : R.NoTriple := by
    apply R.noTriple_of_separated
    intro i j k ij ik jk
    obtain ⟨i,rfl⟩ := cyclicIndex_bijective.surjective i
    obtain ⟨j,rfl⟩ := cyclicIndex_bijective.surjective j
    obtain ⟨k,rfl⟩ := cyclicIndex_bijective.surjective k
    rw [R.at_time,R.at_time,R.at_time,eq]
    exact h.separated i j k (fun e => ij (congrArg _ e)) (fun e => ik (congrArg _ e))
      (fun e => jk (congrArg _ e))
  right
  by_cases rank : R.RankTwo
  · right
    rw [← eq]
    exact R.support_if_few hu hv h.sectors rank
      (R.atMostTwoSided hu hv h.sectors rank sep no)
  left
  rw [← eq]
  exact R.onLine_of_not_rank rank

theorem small_increase {x y l ε : ℝ} (level : x * y = l)
    (hy : y ∈ Icc (3/4 : ℝ) (5/4)) (h : 0 < l) (small : l ≤ ε/2) : |x| < ε := by
  have hp : 0 < x := pos_of_mul_pos_left (level.symm ▸ h) (by linarith [hy.1])
  rw [abs_of_pos hp]
  nlinarith [hy.1]

end
end Tame.Ray.Split

end
