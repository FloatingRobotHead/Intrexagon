module

public import Winding

@[expose] public section
namespace WeakSakuma.Terminal
open Set Topology Function Metric
noncomputable section

variable {X : Type*} [TopologicalSpace X]

namespace HalfSquare

abbrev Box := ↥(closedBall (0 : ℝ × ℝ) 1)
abbrev Rim := ↥(sphere (0 : ℝ × ℝ) 1)
abbrev Side := ↥(Icc (-1 : ℝ) 1)

def edge (r : Rim) : Box := ⟨r.val,sphere_subset_closedBall r.property⟩

theorem edge_emb : IsEmbedding edge :=
  (IsEmbedding.subtypeVal (p := fun x => x ∈ closedBall (0 : ℝ × ℝ) 1)).of_comp_iff.mp
    IsEmbedding.subtypeVal

theorem square_disk :
    ∃ e : StandardDisk ≃ₜ Box, ∀ s, e (diskBoundary s) = edge (square s) := by
  obtain ⟨e,b⟩ := radial_model square
  refine ⟨e,fun s => (b (s,0)).trans ?_⟩
  exact Subtype.ext (by simp [radiusPoint,edge])

theorem bounds {p : ℝ × ℝ} :
    p ∈ closedBall (0 : ℝ × ℝ) 1 ↔ |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]

theorem norm_side (p : Box) :
    ‖p.val‖ = 1 ↔ |p.val.1| = 1 ∨ |p.val.2| = 1 := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [le_antisymm_iff,max_le_iff,le_max_iff,a,b,true_and]

def bottom (x : Side) : Rim :=
  ⟨(x.val,-1),by
    rw [mem_sphere,dist_zero_right,Prod.norm_mk,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_neg,abs_one,max_eq_right (abs_le.mpr x.property)]⟩

def outer : Set Rim := {r | |r.val.1| = 1 ∨ r.val.2 = 1}

def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]

private theorem to_unit {x : ℝ} (m : |x| ≤ 1) : (1+x)/2 ∈ Icc (0:ℝ) 1 := by
  obtain ⟨l,r⟩ := abs_le.mp m
  exact ⟨div_nonneg (neg_le_iff_add_nonneg'.mp l) zero_le_two,
    (div_le_iff₀ two_pos).mpr (by rw [one_mul,← one_add_one_eq_two]; exact add_le_add le_rfl r)⟩

theorem to_side {x : ℝ} (m : x ∈ Icc (0:ℝ) 1) : |2*x-1| ≤ 1 := by
  rw [abs_le,two_mul]
  exact ⟨neg_le_sub_iff_le_add.mpr (le_add_of_nonneg_left (add_nonneg m.1 m.1)),
    sub_le_iff_le_add.mpr (add_le_add m.2 m.2)⟩

def side (t : I) : Side := ⟨2*t.val-1,abs_le.mp (to_side t.property)⟩

theorem side_cont : Continuous side :=
  ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk _

theorem side_bij : Bijective side := by
  constructor
  · intro x y e
    have eq : 2*x.val-1 = 2*y.val-1 := congrArg Subtype.val e
    exact Subtype.ext (mul_left_cancel₀ two_ne_zero (sub_left_inj.mp eq))
  intro x
  refine ⟨⟨_,to_unit (abs_le.mpr x.property)⟩,Subtype.ext ?_⟩
  dsimp [side]
  rw [mul_div_cancel₀ _ two_ne_zero,add_sub_cancel_left]

private theorem half_bounds (p : Box) : (1+p.val.2)/2 ∈ Icc (0:ℝ) 1 :=
  to_unit (bounds.mp p.property).2

def half (b : Bool) (p : Box) : Box :=
  ⟨(p.val.1,sign b * ((1+p.val.2)/2)),bounds.mpr ⟨(bounds.mp p.property).1,by
    dsimp only
    rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (half_bounds p).1]
    exact (half_bounds p).2⟩⟩

theorem half_cont (b : Bool) : Continuous (half b) :=
  (continuous_subtype_val.fst.prodMk (continuous_const.mul
    ((continuous_const.add continuous_subtype_val.snd).div_const (2:ℝ)))).subtype_mk _

theorem half_inj (b : Bool) : Injective (half b) := by
  intro p q eq
  apply Subtype.ext
  apply Prod.ext
  · have a := congrArg (fun z : Box => z.val.1) eq
    exact a
  have e := congrArg (fun z : Box => z.val.2) eq
  have ne : sign b ≠ 0 := abs_ne_zero.mp (by rw [sign_abs]; exact one_ne_zero)
  simpa only [half,mul_right_inj' ne,div_left_inj₀ (two_ne_zero : (2:ℝ) ≠ 0),add_right_inj] using e

theorem half_bottom (x : Side) :
    half true (edge (bottom x)) = half false (edge (bottom x)) := by
  apply Subtype.ext
  simp [half,edge,bottom]

theorem half_meet {p q : Box} (eq : half true p = half false q) :
    ∃ x, p = edge (bottom x) ∧ q = edge (bottom x) := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  have e : (1+p.val.2)/2 = -((1+q.val.2)/2) := by
    simpa only [half,sign,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul] using
      congrArg (fun z : Box => z.val.2) eq
  have zero := (half_bounds p).1.antisymm (e.le.trans (neg_nonpos.mpr (half_bounds q).1))
  rw [eq_comm,div_eq_zero_iff,or_iff_left two_ne_zero,add_eq_zero_iff_neg_eq] at zero
  let x : Side := ⟨p.val.1,abs_le.mp a⟩
  have hp : p = edge (bottom x) := Subtype.ext (Prod.ext rfl zero.symm)
  exact ⟨x,hp,half_inj false (eq.symm.trans ((congrArg (half true) hp).trans (half_bottom _)))⟩

theorem half_cover (p : Box) : ∃ b q, half b q = p := by
  obtain ⟨x,y⟩ := bounds.mp p.property
  obtain ⟨b,h⟩ : ∃ b, sign b * |p.val.2| = p.val.2 := by
    rcases le_total 0 p.val.2 with h|h
    · exact ⟨true,by simp [sign,abs_of_nonneg h]⟩
    exact ⟨false,by simp [sign,abs_of_nonpos h]⟩
  refine ⟨b,⟨(p.val.1,2*|p.val.2|-1),bounds.mpr ⟨x,to_side ⟨abs_nonneg _,y⟩⟩⟩,Subtype.ext (Prod.ext rfl ?_)⟩
  simpa [half] using h

theorem on_outer (b : Bool) (p : Box) :
    ‖(half b p).val‖ = 1 ↔ ∃ r ∈ outer, edge r = p := by
  have e : |(half b p).val.2| = (1+p.val.2)/2 := by
    dsimp only [half]
    rw [abs_mul,sign_abs,one_mul,abs_of_nonneg (half_bounds p).1]
  rw [norm_side,e]
  have h : (1+p.val.2)/2 = 1 ↔ p.val.2 = 1 := by
    rw [div_eq_iff two_ne_zero,one_mul,← one_add_one_eq_two,add_right_inj]
  rw [h]
  change (|p.val.1| = 1 ∨ p.val.2 = 1) ↔ _
  constructor
  · intro z
    have h' : p.val ∈ sphere (0 : ℝ × ℝ) 1 := by
      rw [mem_sphere,dist_zero_right,norm_side]
      exact z.imp_right fun v => by rw [v,abs_one]
    exact ⟨⟨p.val,h'⟩,z,rfl⟩
  rintro ⟨r,h',rfl⟩
  exact h'

theorem paste [T2Space X] (u v : Box → X) (cu : Continuous u) (cv : Continuous v)
    (iu : Injective u) (iv : Injective v)
    (seam : ∀ x, u (edge (bottom x)) = v (edge (bottom x)))
    (cross : ∀ p q, u p = v q → ∃ x, p = edge (bottom x) ∧ q = edge (bottom x)) :
    ∃ f : Box → X, IsClosedEmbedding f ∧
      (∀ p, f (half true p) = u p) ∧ (∀ p, f (half false p) = v p) := by
  let P : C(Box ⊕ Box, Box) := ⟨Sum.elim (half true) (half false),
    continuous_sum_dom.mpr ⟨half_cont true,half_cont false⟩⟩
  let K : C(Box ⊕ Box, X) := ⟨Sum.elim u v,continuous_sum_dom.mpr ⟨cu,cv⟩⟩
  have surj : Surjective P := by
    intro x
    obtain ⟨b,q,rfl⟩ := half_cover x
    cases b
    · exact ⟨.inr q,rfl⟩
    exact ⟨.inl q,rfl⟩
  have both (p q) : half true p = half false q ↔ u p = v q := by
    constructor
    · intro e
      obtain ⟨x,rfl,rfl⟩ := half_meet e
      exact seam x
    intro e
    obtain ⟨x,rfl,rfl⟩ := cross p q e
    exact half_bottom x
  have iff (p q) : P p = P q ↔ K p = K q := by
    cases p <;> cases q
    · exact (half_inj true).eq_iff.trans iu.eq_iff.symm
    · exact both _ _
    · exact eq_comm.trans ((both _ _).trans eq_comm)
    exact (half_inj false).eq_iff.trans iv.eq_iff.symm
  obtain ⟨f,h,e⟩ := embed_image P K surj iff
  exact ⟨f,h,fun p => e (.inl p),fun p => e (.inr p)⟩

end HalfSquare
open HalfSquare

abbrev Simplex := ↥{w : ℝ × ℝ | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1}

def sides : Set Simplex := {w | w.val.1 = 0 ∨ w.val.2 = 0 ∨ w.val.1+w.val.2 = 1}

variable {X : Type*} [TopologicalSpace X]

namespace HalfSquare

def triCoord (p : ℝ × ℝ) :=
  ((2*p.1 + 1 - min p.1 p.2)/4, (2*p.2 + 1 - min p.1 p.2)/4)

def boxCoord (w : ℝ × ℝ) :=
  (2*(w.1 + min w.1 w.2)-1,2*(w.2 + min w.1 w.2)-1)

private theorem tri_limits (p : ℝ × ℝ) :
    min (triCoord p).1 (triCoord p).2 = (1 + min p.1 p.2)/4 ∧
    (triCoord p).1 + (triCoord p).2 = (1 + max p.1 p.2)/2 := by
  dsimp only [triCoord]
  rw [min_div_div_right (by norm_num : (0:ℝ) ≤ 4), min_sub_sub_right,
    min_add_add_right, ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · rw [two_mul,add_right_comm,add_sub_cancel_right,add_comm]
  rw [← sub_eq_iff_eq_add'.mpr (min_add_max p.1 p.2).symm]
  ring

def tri (p : Box) : Simplex :=
  ⟨triCoord p.val,by
    obtain ⟨a,b⟩ := bounds.mp p.property
    obtain ⟨l,u⟩ := abs_le.mp a
    obtain ⟨k,v⟩ := abs_le.mp b
    obtain ⟨e,f⟩ := tri_limits p.val
    have m : 0 ≤ min (triCoord p.val).1 (triCoord p.val).2 := by
      rw [e]
      exact div_nonneg (neg_le_iff_add_nonneg'.mp (le_min l k)) (by norm_num)
    refine ⟨(le_min_iff.mp m).1,(le_min_iff.mp m).2,?_⟩
    rw [f]
    exact (to_unit (abs_le.mpr ⟨l.trans (le_max_left ..),max_le u v⟩)).2⟩

def box (w : Simplex) : Box :=
  ⟨boxCoord w.val,by
    obtain ⟨a,b,c⟩ := w.property
    have d := le_min a b
    apply bounds.mpr
    exact ⟨to_side ⟨add_nonneg a d,(add_le_add le_rfl (min_le_right _ _)).trans c⟩,
      to_side ⟨add_nonneg b d,(add_comm _ _).le.trans ((add_le_add (min_le_left _ _) le_rfl).trans c)⟩⟩⟩

theorem tri_left : LeftInverse box tri := by
  intro p
  apply Subtype.ext
  dsimp only [box,boxCoord,tri]
  rw [(tri_limits _).1]
  apply Prod.ext <;> dsimp [triCoord] <;> ring

theorem tri_right : RightInverse box tri := by
  intro w
  apply Subtype.ext
  dsimp only [box,tri,boxCoord,triCoord]
  rw [min_sub_sub_right,← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),min_add_add_right]
  apply Prod.ext <;> dsimp <;> ring

theorem tri_cont : Continuous tri := by
  unfold tri triCoord
  fun_prop

theorem tri_edge (p : Box) : tri p ∈ sides ↔ ‖p.val‖ = 1 := by
  obtain ⟨a,b⟩ := bounds.mp p.property
  obtain ⟨l,u⟩ := abs_le.mp a
  obtain ⟨k,v⟩ := abs_le.mp b
  rw [norm_side,abs_eq (by norm_num : 0 ≤ (1:ℝ)),abs_eq (by norm_num : 0 ≤ (1:ℝ))]
  obtain ⟨e,f⟩ := tri_limits p.val
  have h := (tri p).property
  have m : min (triCoord p.val).1 (triCoord p.val).2 = 0 ↔
      (tri p).val.1 = 0 ∨ (tri p).val.2 = 0 := by
    change _ ↔ (triCoord p.val).1 = 0 ∨ (triCoord p.val).2 = 0
    simp only [le_antisymm_iff,min_le_iff,le_min_iff,show 0 ≤ (triCoord p.val).1 from h.1,
      show 0 ≤ (triCoord p.val).2 from h.2.1,and_true]
  change (tri p).val.1 = 0 ∨ (tri p).val.2 = 0 ∨
    (triCoord p.val).1 + (triCoord p.val).2 = 1 ↔ _
  rw [← or_assoc,← m,e,f,div_eq_zero_iff,div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
  rw [add_eq_zero_iff_neg_eq, show (1:ℝ)*2 = 1+1 by norm_num, add_right_inj]
  simp only [show (4:ℝ) ≠ 0 by norm_num,or_false,le_antisymm_iff,min_le_iff,le_min_iff,
    le_max_iff,max_le_iff,l,k,u,v,and_true,true_and]
  tauto

end HalfSquare

variable {X : Type*} [TopologicalSpace X]

namespace HalfSquare

theorem one_turn {F : ℝ → ℝ} (cf : Continuous F) (mono : StrictMonoOn F (Icc 0 1))
    (ends : F 1 = F 0 + 1) :
    ∃ g : T ≃ₜ T, ∀ x ∈ Ico (0 : ℝ) 1, g (modOne x) = modOne (F x) := by
  let h := AddCircle.liftIco (1 : ℝ) 0 (modOne ∘ F)
  have ch : Continuous h := by
    apply AddCircle.liftIco_zero_continuous _ (modOne_cont.comp cf).continuousOn
    have one : modOne 1 = 0 := by simpa using modOne_integer 1
    simp [ends,modOne_add,one]
  have eh (x) (hx : x ∈ Ico (0 : ℝ) 1) : h (modOne x) = modOne (F x) :=
    AddCircle.liftIco_zero_coe_apply (f := modOne ∘ F) hx
  have bounded {x} (hx : x ∈ Ico (0 : ℝ) 1) : F x ∈ Ico (F 0) (F 0 + 1) := by
    rw [← ends]
    exact mono.image_Ico_subset (mem_image_of_mem _ hx)
  have inj : Injective h := by
    intro s t e
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico s
    obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico t
    have eq : modOne (F x) = modOne (F y) := (eh x hx).symm.trans (e.trans (eh y hy))
    have E := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bounded hx) (bounded hy)).mp eq
    rw [mono.injOn ⟨hx.1,hx.2.le⟩ ⟨hy.1,hy.2.le⟩ E]
  have surj : Surjective h := by
    intro s
    let z := AddCircle.equivIco 1 (F 0) s
    have hz : z.val ∈ Ico (F 0) (F 1) := by rw [ends]; exact z.property
    obtain ⟨t,ht,e⟩ := intermediate_value_Ico zero_le_one cf.continuousOn hz
    refine ⟨modOne t,?_⟩
    rw [eh t ht,e]
    exact AddCircle.coe_equivIco
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨inj,surj⟩) ch,eh⟩

theorem quarter_mem (t : I) : t.val/4 ∈ Ico (0:ℝ) 1 ∧ t.val/4 ≤ 1/4 := by
  have m := div_le_div_of_nonneg_right t.property.2 (by norm_num : (0:ℝ) ≤ 4)
  exact ⟨⟨div_nonneg t.property.1 (by norm_num),m.trans_lt (by norm_num)⟩,m⟩

private theorem increasing_out {a : I → ℝ} (ca : Continuous a) (ma : StrictMono a)
    (inj : Injective (modOne ∘ a)) :
    ∃ g : T ≃ₜ T, (∀ t : I, g (modOne (t.val/4)) = modOne (a t)) ∧
      ∃ A B : ℝ, ∀ x ∈ Ioo (1/4:ℝ) 1, g (modOne x) = modOne (A + B*x) := by
  have gap : a 1 < a 0 + 1 := by
    by_contra! big
    obtain ⟨t,e⟩ := intermediate_value_univ 0 1 ca (show a 0 + 1 ∈ Icc (a 0) (a 1) from
      ⟨le_add_of_nonneg_right zero_le_one,big⟩)
    have one : modOne 1 = 0 := by simpa using modOne_integer 1
    have ht : t = 0 := inj (by simp [e,modOne_add,one])
    rw [ht] at e
    exact one_ne_zero (add_eq_left.mp e.symm)
  let c := (a 0 + 1 - a 1)/3
  have pos : 0 < c := div_pos (sub_pos.mpr gap) (by norm_num)
  let quarter := fun x : ℝ => projIcc (0:ℝ) 1 zero_le_one (4*x)
  have right {x} (h : 1 ≤ 4*x) : quarter x = 1 := projIcc_of_right_le _ h
  let F := fun x : ℝ => a (quarter x) + max (4*x-1) 0 * c
  have cf : Continuous F :=
    (ca.comp (continuous_projIcc.comp (continuous_const.mul continuous_id'))).add (by fun_prop)
  have left (t : I) : F (t.val/4) = a t := by
    unfold F
    unfold quarter
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),projIcc_of_mem _ t.property,
      max_eq_right (sub_nonpos.mpr t.property.2),zero_mul,add_zero]
  have ends : F 1 = F 0 + 1 := by
    have e : F 0 = a 0 := by simpa using left 0
    have q := right (x := 1) (by norm_num)
    rw [e]
    unfold F c
    rw [q,max_eq_left (by norm_num)]
    ring
  have mono : StrictMonoOn F (Icc 0 1) := by
    intro x hx y _ lt
    have xy := mul_lt_mul_of_pos_left lt (by norm_num : (0:ℝ) < 4)
    rcases lt_or_ge (4*x) 1 with l|l
    · apply add_lt_add_of_lt_of_le
      · apply ma
        change (projIcc _ _ _ (4*x)).val < (projIcc _ _ _ (4*y)).val
        rw [projIcc_of_mem _ ⟨mul_nonneg (by norm_num) hx.1,l.le⟩]
        exact lt_max_of_lt_right (lt_min l xy)
      exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_right xy.le _) le_rfl) pos.le
    unfold F
    rw [right l,right (l.trans xy.le),max_eq_left (sub_nonneg.mpr l),
      max_eq_left (sub_nonneg.mpr (l.trans xy.le))]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right xy _) pos) _
  obtain ⟨g,hg⟩ := one_turn cf mono ends
  refine ⟨g,fun t => ?_,a 1-c,4*c,?_⟩
  · rw [hg _ (quarter_mem t).1,left]
  rintro x ⟨hx,hx'⟩
  have b := (div_lt_iff₀' (by norm_num : (0:ℝ) < 4)).mp hx
  rw [hg x ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans hx.le,hx'⟩]
  unfold F
  rw [right b.le,max_eq_left (sub_nonneg.mpr b.le),sub_mul,one_mul,
    sub_add_eq_add_sub,← add_sub_assoc,mul_right_comm]

theorem arc_extension {u : I → T} (cu : Continuous u) (iu : Injective u) :
    ∃ g : T ≃ₜ T, (∀ t : I, g (modOne (t.val/4)) = u t) ∧
      ∃ A B : ℝ, ∀ x ∈ Ioo (1/4:ℝ) 1, g (modOne x) = modOne (A + B*x) := by
  obtain ⟨a,ca,ha⟩ := real_lift u cu
  have inj : Injective (modOne ∘ a) := (show modOne ∘ a = u from funext ha).symm ▸ iu
  rcases ca.strictMono_of_inj (fun _ _ h => inj (congrArg modOne h)) with m|m
  · obtain ⟨g,e,h⟩ := increasing_out ca m inj
    exact ⟨g,fun t => (e t).trans (ha t),h⟩
  have neg (x : ℝ) : modOne (-x) = -modOne x := AddCircle.coe_neg _
  have mi : StrictMono (fun t => -a t) := fun _ _ e => neg_lt_neg (m e)
  have ni : Injective (modOne ∘ (fun t => -a t)) := by
    intro s t e
    apply inj
    simpa only [comp_apply,neg,neg_inj] using e
  obtain ⟨g,e,A,B,h⟩ := increasing_out ca.neg mi ni
  refine ⟨g.trans (Homeomorph.neg T),fun t => ?_,-A,-B,?_⟩
  · change -g (modOne (t.val/4)) = u t
    rw [e,Pi.neg_apply,neg,neg_neg,ha]
  intro x hx
  change -g (modOne x) = _
  rw [h x hx,← neg]
  congr 1
  ring

def start : T ≃ₜ Rim := square.trans (Homeomorph.neg Rim)

theorem start_side (t : I) : start (modOne (t.val/4)) = bottom (side t) := by
  apply Subtype.ext
  obtain ⟨m,q⟩ := quarter_mem t
  have h := Ico_subset_Icc_self m
  change -(square (modOne (t.val/4))).val = (2*t.val-1,-1)
  unfold modOne
  rw [square_apply h,squareParam,ite_eq_left q]
  exact Prod.ext (by dsimp; ring) rfl

def inside : Set Side := {x | |x.val| < 1}

theorem outer_eq : outer = univ \ bottom '' inside := by
  ext r
  simp only [mem_sdiff,mem_univ,true_and]
  constructor
  · rintro h ⟨x,hx,rfl⟩
    change |x.val| = 1 ∨ (-1:ℝ) = 1 at h
    exact h.elim (ne_of_lt hx) (by norm_num)
  intro h
  by_contra bad
  change ¬ (|r.val.1| = 1 ∨ r.val.2 = 1) at bad
  obtain ⟨a,b⟩ := not_or.mp bad
  have sideR : |r.val.1| = 1 ∨ |r.val.2| = 1 := by
    apply (norm_side (edge r)).mp
    simpa only [mem_sphere,dist_zero_right] using! r.property
  have y := ((abs_eq (zero_le_one : (0:ℝ) ≤ 1)).mp (sideR.resolve_left a)).resolve_left b
  have x : |r.val.1| ≤ 1 := (bounds.mp (edge r).property).1
  exact h ⟨⟨r.val.1,abs_le.mp x⟩,lt_of_le_of_ne x a,Subtype.ext (Prod.ext rfl y.symm)⟩

theorem outer_image {a : Rim → X} (ea : IsEmbedding a) :
    a '' outer = range a \ (a ∘ bottom) '' inside := by
  rw [outer_eq,image_sdiff ea.injective,image_univ,image_image]
  rfl

end HalfSquare

structure ArcData (U B V D R : Set X) where
  arc : Side → X
  emb : IsEmbedding arc
  meet : U ∩ V = range arc
  shared : range arc ⊆ B ∩ D
  result : R = (B ∪ D) \ arc '' inside

namespace Simplicial
variable {Vtx : Type*} {a b c : Vtx} {mark : X → Set Vtx}

def face (a b c : Vtx) : Set (Set Vtx) :=
  {s | s.Nonempty ∧ s ⊆ {a,b,c}}

def line (b c : Vtx) : Set (Set Vtx) :=
  {s | s.Nonempty ∧ s ⊆ {b,c}}

def rimCells (a b c : Vtx) := line a b ∪ line a c ∪ line b c

def seamCells (legs : Bool) (a b c : Vtx) :=
  if legs then line a b ∪ line a c else line b c

def ends (b c : Vtx) : Set (Set Vtx) := {{b},{c}}

theorem rim_sub : rimCells a b c ⊆ face a b c := by
  rintro s ((⟨h,k⟩|⟨h,k⟩)|⟨h,k⟩) <;> refine ⟨h,k.trans ?_⟩ <;>
    simp [insert_subset_iff]

theorem seam_sub (legs : Bool) : seamCells legs a b c ⊆ rimCells a b c := by
  cases legs
  · exact subset_union_right
  exact subset_union_left

structure Chart (mark : X → Set Vtx) (a b c : Vtx) where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  f : Simplex → X
  emb : IsEmbedding f
  image : range f = mark ⁻¹' face a b c
  labels : ∀ w i, i ∈ mark (f w) ↔
    (i = a ∧ w.val.1 + w.val.2 ≠ 1) ∨
    (i = b ∧ w.val.1 ≠ 0) ∨ (i = c ∧ w.val.2 ≠ 0)

namespace Chart
variable (t : Chart mark a b c)

theorem mem (w : Simplex) : mark (t.f w) ∈ face a b c :=
  show t.f w ∈ mark ⁻¹' face a b c by rw [← t.image]; exact mem_range_self _

theorem step (w : Simplex) :
    (mark (t.f w) ∈ line a b ↔ w.val.2 = 0) ∧
    (mark (t.f w) ∈ line a c ↔ w.val.1 = 0) ∧
    (mark (t.f w) ∈ line b c ↔ w.val.1 + w.val.2 = 1) := by
  have z := (t.mem w).1
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w c).mpr (.inr (.inr ⟨rfl,ne⟩)))
    simp [t.ac.symm,t.bc.symm] at bad
  · intro h
    refine ⟨z,fun i hi => ?_⟩
    rw [t.labels] at hi
    simp only [h,ne_eq,not_true_eq_false,and_false,or_false] at hi
    exact hi.imp And.left And.left
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w b).mpr (.inr (.inl ⟨rfl,ne⟩)))
    simp [t.ab.symm,t.bc] at bad
  · intro h
    refine ⟨z,fun i hi => ?_⟩
    rw [t.labels] at hi
    simp only [h,ne_eq,not_true_eq_false,and_false,false_or] at hi
    exact hi.imp And.left And.left
  · intro h
    by_contra ne
    have bad := h.2 ((t.labels w a).mpr (.inl ⟨rfl,ne⟩))
    simp [t.ab,t.ac] at bad
  intro h
  refine ⟨z,fun i hi => ?_⟩
  rw [t.labels] at hi
  simp only [h,ne_eq,not_true_eq_false,and_false,false_or] at hi
  exact hi.imp And.left And.left

theorem rim (w : Simplex) : mark (t.f w) ∈ rimCells a b c ↔ w ∈ sides := by
  obtain ⟨h,k,l⟩ := t.step w
  simp only [rimCells,mem_union,h,k,l,sides,mem_ofPred_eq,or_assoc]
  exact or_left_comm

theorem preimage {L : Set (Set Vtx)} (sub : L ⊆ face a b c) {U : Set Simplex}
    (h : ∀ w, mark (t.f w) ∈ L ↔ w ∈ U) : t.f '' U = mark ⁻¹' L := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (h w).mpr hw
  intro hx
  have hf : x ∈ range t.f := by rw [t.image]; exact sub hx
  obtain ⟨w,rfl⟩ := hf
  exact ⟨w,(h w).mp hx,rfl⟩

end Chart

def path (legs : Bool) (s : Side) : Simplex :=
  ⟨if legs then (max s.val 0,max (-s.val) 0) else ((1+s.val)/2,(1-s.val)/2),by
    cases legs
    · dsimp
      exact ⟨div_nonneg (neg_le_iff_add_nonneg'.mp s.property.1) zero_le_two,
        div_nonneg (sub_nonneg.mpr s.property.2) zero_le_two,
        by rw [← add_div,add_add_sub_cancel,add_self_div_two]⟩
    exact ⟨le_max_right _ _,le_max_right _ _,
      (posPart_add_negPart s.val).le.trans (abs_le.mpr s.property)⟩⟩

theorem path_cont (legs : Bool) : Continuous (path legs) := by
  cases legs <;> unfold path <;> dsimp <;> fun_prop

theorem path_diff (legs : Bool) (s : Side) :
    (path legs s).val.1 - (path legs s).val.2 = s.val := by
  cases legs
  · dsimp [path]; rw [← sub_div,add_sub_sub_cancel,add_self_div_two]
  exact posPart_sub_negPart s.val

theorem path_inj (legs : Bool) : Injective (path legs) := by
  intro x y e
  apply Subtype.ext
  rw [← path_diff legs x,e,path_diff]

theorem path_range (legs : Bool) (w : Simplex) :
    w ∈ range (path legs) ↔
    if legs then w.val.1 = 0 ∨ w.val.2 = 0 else w.val.1 + w.val.2 = 1 := by
  constructor
  · rintro ⟨s,rfl⟩
    cases legs
    · dsimp [path]; rw [← add_div,add_add_sub_cancel,add_self_div_two]
    dsimp [path]
    rcases le_total 0 s.val with h|h
    · exact .inr (max_eq_right (neg_nonpos.mpr h))
    exact .inl (max_eq_right h)
  intro h
  obtain ⟨l,u,b⟩ := w.property
  have k : |w.val.1-w.val.2| ≤ 1 := (abs_sub w.val.1 w.val.2).trans (by rw [abs_of_nonneg l,abs_of_nonneg u]; exact b)
  refine ⟨⟨w.val.1-w.val.2,abs_le.mp k⟩,Subtype.ext ?_⟩
  cases legs
  · dsimp at h
    dsimp [path]
    have e (x y : ℝ) (p : x+y=1) : ((1+(x-y))/2,(1-(x-y))/2) = (x,y) := by
      rw [← p,add_add_sub_cancel,add_self_div_two,
        add_sub_sub_cancel,add_self_div_two]
    exact e _ _ h
  dsimp [path]
  dsimp at h
  rcases h with e|e
  · apply Prod.ext <;> simp [e,max_eq_left u,max_eq_right (neg_nonpos.mpr u)]
  apply Prod.ext <;> simp [e,max_eq_left l,max_eq_right (neg_nonpos.mpr l)]

namespace Chart
variable (t : Chart mark a b c)

theorem path_image (legs : Bool) :
    range (t.f ∘ path legs) = mark ⁻¹' seamCells legs a b c := by
  rw [range_comp]
  apply t.preimage ((seam_sub legs).trans rim_sub)
  intro w
  obtain ⟨h,k,l⟩ := t.step w
  rw [path_range]
  cases legs <;> simp [seamCells,h,k,l,or_comm]

theorem path_ends (legs : Bool) (s : Side) :
    mark (t.f (path legs s)) ∈ ends b c ↔ |s.val| = 1 := by
  obtain ⟨x,y,r⟩ := t.step (path legs s)
  have h := path_diff legs s
  constructor
  · rintro (e|e)
    · change mark (t.f (path legs s)) = {b} at e
      have u := x.mp (by rw [e]; simp [line])
      have a := r.mp (by rw [e]; simp [line])
      rw [u,add_zero] at a
      rw [← h,u,sub_zero,a,abs_one]
    change mark (t.f (path legs s)) = {c} at e
    have u := y.mp (by rw [e]; simp [line])
    have a := r.mp (by rw [e]; simp [line])
    rw [u,zero_add] at a
    rw [← h,u,zero_sub,a,abs_neg,abs_one]
  intro e
  rcases (abs_eq zero_le_one).mp e with i|i
  · left
    ext j
    rw [t.labels]
    cases legs <;> norm_num [path,i]
  right
  ext j
  rw [t.labels]
  cases legs <;> norm_num [path,i]

theorem inside_image (legs : Bool) : (t.f ∘ path legs) '' inside =
    mark ⁻¹' (seamCells legs a b c \ ends b c) := by
  rw [preimage_sdiff,← t.path_image,← image_univ,← image_sdiff_preimage]
  apply congrArg (Set.image _)
  ext s
  simp only [inside,mem_ofPred_eq,mem_sdiff,mem_univ,true_and,mem_preimage,comp_apply,t.path_ends]
  exact (abs_le.mpr s.property).lt_iff_ne

structure Join (legs : Bool) (a b c : Vtx) (A E F G H : Set (Set Vtx)) : Prop where
  common : A ∩ F = seamCells legs a b c
  onBoundary : seamCells legs a b c ⊆ E ∩ G
  remaining : H = (E ∪ G) \ (seamCells legs a b c \ ends b c)

def arcData {legs : Bool} {A E F G H : Set (Set Vtx)} (t : Chart mark a b c)
    (j : Join legs a b c A E F G H) :
    ArcData (mark ⁻¹' A) (mark ⁻¹' E) (mark ⁻¹' F) (mark ⁻¹' G) (mark ⁻¹' H) where
  arc := t.f ∘ path legs
  emb := t.emb.comp ((path_cont legs).isClosedEmbedding (path_inj legs)).isEmbedding
  meet := by rw [t.path_image,← preimage_inter,j.common]
  shared := by rw [t.path_image]; exact preimage_mono j.onBoundary
  result := by rw [t.inside_image,j.remaining]; rfl

end Chart
end Simplicial

end
end WeakSakuma.Terminal
end
