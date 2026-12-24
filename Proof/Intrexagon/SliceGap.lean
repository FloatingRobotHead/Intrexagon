module

public import Intrexagon.SliceChord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Slice
open Set Filter Topology Placed Chord Support Level Graph
noncomputable section

variable {S A B : Set Pt} {z q d u v : Pt} {σ m s x y r : ℝ}

def Fan (S : Set Pt) (σ m : ℝ) :=
  ∀ s > m, ∃ p ∈ S, 0 < X σ p ∧ p.2 < s * X σ p

def Rises (S : Set Pt) (σ m : ℝ) :=
  ∃ p ∈ S, 0 < X σ p ∧ m * X σ p < p.2

def Floor (S : Set Pt) (σ m : ℝ) :=
  ∀ p ∈ S, m * X σ p ≤ p.2

def LocalGap (A B : Set Pt) (σ : ℝ) :=
  ∀ᶠ z in 𝓝 (0 : Pt), Blocks A z → Blocks B z → 0 < X σ z →
    z ∉ interior (convexHull ℝ (A ∪ B))

theorem Floor.strict (f : Floor S σ m) (v : z ∈ interior (convexHull ℝ S)) :
    m * X σ z < z.2 :=
  (zero_add _).symm.trans_lt (above_plane (r := 0)
    (s := m) (σ := σ) (fun _ h => by rw [zero_add]; exact f _ h) v)

theorem LocalGap.symm (g : LocalGap A B σ) : LocalGap B A σ := by
  filter_upwards [g] with z h b a x
  rw [union_comm]
  exact h a b x

theorem Fan.overlap (n : σ ≠ 0) (o : (0:Pt) ∈ A) (p : (0:Pt) ∈ B)
    (f : Fan A σ m) (g : Fan B σ m) (a : Rises A σ m) (b : Rises B σ m) :
    (interior (convexHull ℝ A) ∩ interior (convexHull ℝ B)).Nonempty := by
  obtain ⟨u,mu,xu,hu⟩ := a
  obtain ⟨v,mv,xv,hv⟩ := b
  obtain ⟨s,ms,r⟩ := exists_between (lt_min ((lt_div_iff₀ xu).mpr hu) ((lt_div_iff₀ xv).mpr hv))
  obtain ⟨d,md,xd,ld⟩ := f s ms
  obtain ⟨e,me,xe,le⟩ := g s ms
  obtain ⟨x,px,l⟩ := exists_between (lt_min (lt_min xu xv) (lt_min xd xe))
  let z : Pt := (x/σ,s*x)
  have eq : X σ z = x := mul_div_cancel₀ x n
  have sz : z.2 / X σ z = s := by rw [eq]; exact mul_div_cancel_right₀ s px.ne'
  have h := (lt_min_iff.mp l)
  have k := lt_min_iff.mp h.1
  have j := lt_min_iff.mp h.2
  have q := lt_min_iff.mp r
  refine ⟨z,wedge o md mu n (px.trans_eq eq.symm) (eq.trans_lt j.1)
    (eq.trans_lt k.1) ?_ ?_,wedge p me mv n (px.trans_eq eq.symm) (eq.trans_lt j.2)
    (eq.trans_lt k.2) ?_ ?_⟩
  · rw [sz]; exact (div_lt_iff₀ xd).mpr ld
  · rw [sz]; exact q.1
  · rw [sz]; exact (div_lt_iff₀ xe).mpr le
  rw [sz]; exact q.2

theorem flat_gap (n : σ ≠ 0) (f : Floor (A ∪ B) σ m) (a : Branch A)
    (u : Fan A σ m) (e : ¬ Rises A σ m) : LocalGap A B σ := by
  obtain ⟨d,md,p,_⟩ := u _ (lt_add_one m)
  have c : Continuous (X σ) := continuous_const.mul continuous_fst
  filter_upwards [c.continuousAt (gt_mem_nhds (show X σ 0 < X σ d by simpa using p))]
    with z l h _ x v
  obtain ⟨q,mq,eq,y⟩ := a.above h n md x l
  exact e ⟨q,mq,eq.symm ▸ x,by rw [eq]; exact (f.strict v).trans y⟩

theorem tilted_gap (n : σ ≠ 0) (f : Floor (A ∪ B) σ m) (a : Branch A)
    (u : Fan A σ m) (e : ¬ Fan B σ m) : LocalGap A B σ := by
  unfold Fan at e
  push Not at e
  obtain ⟨α,g,up⟩ := e
  obtain ⟨d,md,p,h⟩ := u α g
  have c : Continuous (X σ) := continuous_const.mul continuous_fst
  have ct : Continuous (fun z => m * X σ z + α * (X σ d - X σ z)) := by fun_prop
  have near : d.2 < m * X σ 0 + α * (X σ d - X σ 0) := by simpa using h
  filter_upwards [c.continuousAt (gt_mem_nhds (show X σ 0 < X σ d by simpa using p)),
    ct.continuousAt (lt_mem_nhds near)] with z dx bound v _ x bad
  have q := f.strict bad
  obtain ⟨s,k,y⟩ := a.lower v n md x dx
  have ms := lt_of_mul_lt_mul_right (q.trans_le k) x.le
  have sa : s < α := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr dx.le)
    exact lt_of_add_lt_add_left (((add_le_add q.le le_rfl).trans (y d md)).trans_lt bound)
  have lower : ∀ t ∈ A ∪ B, (z.2-s*X σ z) + s*X σ t ≤ t.2 := by
    rintro t (mt|mt)
    · simpa only [mul_sub,← add_sub_assoc,sub_add_eq_add_sub] using y t mt
    have good : s*X σ t ≤ t.2 := by
      rcases le_or_gt (X σ t) 0 with l|l
      · exact (mul_le_mul_of_nonpos_right ms.le l).trans (f t (.inr mt))
      exact (mul_le_mul_of_nonneg_right sa.le l.le).trans (up _ mt l)
    exact (add_le_of_nonpos_left (sub_nonpos.mpr k)).trans good
  have no := above_plane lower bad
  rw [sub_add_cancel] at no
  exact lt_irrefl _ no

theorem gap (n : σ ≠ 0) (f : Floor (A ∪ B) σ m) (a : Branch A) (b : Branch B)
    (u : Fan (A ∪ B) σ m) (d : Disjoint (interior (convexHull ℝ A)) (interior (convexHull ℝ B))) :
    LocalGap A B σ := by
  have fb : Floor (B ∪ A) σ m := by rwa [union_comm]
  by_cases fa : Fan A σ m
  · by_cases g : Fan B σ m
    · by_cases ra : Rises A σ m
      · have none : ¬ Rises B σ m := fun rb => (fa.overlap n a.zero b.zero g ra rb).ne_empty
          (disjoint_iff_inter_eq_empty.mp d)
        exact (flat_gap n fb b g none).symm
      exact flat_gap n f a fa ra
    exact tilted_gap n f a fa g
  have v : Fan B σ m := by
    unfold Fan at fa
    push Not at fa
    obtain ⟨r,p,off⟩ := fa
    intro s l
    obtain ⟨z,mz,x,h⟩ := u _ (lt_min l p)
    have g : z.2 < r * X σ z := h.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) x.le)
    exact ⟨z,mz.resolve_left (fun k => g.not_ge (off _ k x)),x,
      h.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) x.le)⟩
  exact (tilted_gap n fb b v fa).symm

end
end Tame.Slice

end
