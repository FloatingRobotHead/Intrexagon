module

public import Tame.Statement
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology

namespace Tame
def canon (i : Fin 6) (s : Time) : Fin 6 × EdgeTime :=
  if h : (s:ℝ)<1 then (i,⟨s,s.property.1,h⟩) else (i+1,⟨0,by constructor <;> norm_num⟩)

theorem canon_eq (v : Fin 6 → Space) (i : Fin 6) (s : Time) :
    polygonMap v (canon i s)=edge (v i) (v (i+1)) s := by
  unfold canon; split_ifs with h
  · rfl
  · rw [le_antisymm s.property.2 (le_of_not_gt h)]; simp [polygonMap,edge]

namespace Direct

abbrev E := ℝ × ℝ × ℝ

def coordinates : Space ≃ₜ E :=
  (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).trans
    ((Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.trans
      ((Homeomorph.refl ℝ).prodCongr Homeomorph.finTwoArrow))

abbrev V6 := Fin 6 → Space
def Easy (S : Set Space) := ∃ F : Space ≃ₜ Space, F '' S = roundCircle
def Knotted (v : Fin 6 → Space) :=
  Function.Injective (polygonMap v) ∧ ¬ Easy (range (polygonMap v))

def L (A B : Space) := edge A B '' Icc (0:ℝ) 1
def T (A B C : Space) : Set Space :=
  {p | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ p = a • A + b • B + c • C}

lemma compactL (A B : Space) : IsCompact (L A B) :=
  isCompact_Icc.image (by unfold edge; fun_prop)

lemma seg (A B : Space) : L A B = segment ℝ A B := (segment_eq_image ℝ A B).symm
lemma Lrev (A B : Space) : L A B = L B A := by rw [seg,seg,segment_symm]

def roof (t : ℝ) := min (2*t) (2-2*t)
def ridge (t : Time) : E := (roof t,t.val,0)
def base (t : Time) : E := (0,t.val,0)

open Metric in
lemma dropRoof (S : Set E) (c : IsCompact S)
    (free : ∀ t h : ℝ, 0 ≤ h → h ≤ roof t → (h,t,(0:ℝ)) ∈ S → roof t = 0) :
    ∃ F : E ≃ₜ E, F '' (range ridge ∪ S) = range base ∪ S := by
  let h (z : ℝ × ℝ) := max 0 (roof z.1)
  let squash (p : E) := (max 0 (max (-p.1) (p.1-h p.2)),p.2)
  let K := insert ((1,0,0) : E) (squash '' S)
  have cl : IsClosed K := ((c.image (show Continuous squash by unfold squash h roof; fun_prop)).insert _).isClosed
  let d (z : ℝ × ℝ) := infDist (0,z.1,(0:ℝ)) K
  let r (z : ℝ × ℝ) := max 0 (d z - |z.2|)
  have cd : Continuous d := (continuous_infDist_pt K).comp (by fun_prop)
  have ch : Continuous h := by unfold h roof; fun_prop
  have hr (z) : 0 ≤ r z := le_max_left _ _
  have hh (z) : 0 ≤ h z := le_max_left _ _
  have hd (z) : 0 ≤ d z := infDist_nonneg
  have vanish (z) (e : d z = 0) : h z = 0 := by
    have k := (cl.mem_iff_infDist_zero (insert_nonempty _ _)).mpr e
    simp [K,squash,h] at k
    unfold h; grind
  let B (f : ℝ × ℝ → ℝ) (p : E) :=
    min p.1 0 + max (p.1-h p.2) 0 + h p.2 * min (max 0 (p.1+f p.2)) (r p.2) + d p.2 * p.1
  have make (f) (cf : Continuous f) : ∃ F : E ≃ₜ E, ∀ p, F p = (B f p,p.2) := by
    have cb : Continuous (B f) := by unfold B r; fun_prop
    have inc (z) : StrictMono (fun x : ℝ => B f (x,z)) := by
      intro x y l
      rcases (hd z).eq_or_lt with e|e
      · simp [B,vanish z e.symm,e.symm]; grind
      exact add_lt_add_of_le_of_lt (by have := hh z; gcongr) (mul_lt_mul_of_pos_left l e)
    have sur (z) : Function.Surjective (fun x : ℝ => B f (x,z)) := by
      intro x
      apply intermediate_value_univ (min 0 (x-h z*r z)) (max 0 (x+h z)) (cb.comp (continuous_id.prodMk continuous_const))
      have lo := mul_nonpos_of_nonneg_of_nonpos (hd z) (min_le_left 0 (x-h z*r z))
      have hi := mul_nonneg (hd z) (le_max_left 0 (x+h z))
      have a := mul_le_mul_of_nonneg_left (min_le_right (max 0 (min 0 (x-h z*r z)+f z)) (r z)) (hh z)
      have b := mul_nonneg (hh z) (le_min (le_max_left 0 (max 0 (x+h z)+f z)) (hr z))
      simp only [Function.comp_apply,id_eq,B,mem_Icc]; grind [hh z]
    let e (z) := (inc z).orderIsoOfSurjective _ (sur z)
    refine ⟨⟨Equiv.prodCongrLeft (fun z => (e z).toEquiv),cb.prodMk continuous_snd,?_⟩,fun _ => rfl⟩
    refine Continuous.prodMk (f:=fun p : E => (e p.2).symm p.1) ?_ continuous_snd
    have ca (a : ℝ) : Continuous fun p : E => e p.2 a :=
      cb.comp (continuous_const.prodMk continuous_snd)
    simp only [continuous_iff_continuousAt,ContinuousAt,tendsto_order,OrderIso.lt_symm_apply,OrderIso.symm_apply_lt]
    exact fun _ => ⟨fun a => (ca a).continuousAt.eventually_lt continuousAt_fst,
      fun a => continuousAt_fst.eventually_lt (ca a).continuousAt⟩
  obtain ⟨F,a⟩ := make (-h) ch.neg
  obtain ⟨G,b⟩ := make r (by unfold r; fun_prop)
  refine ⟨F.trans G.symm,?_⟩
  apply G.injective.image_injective
  rw [← image_comp,show G ∘ F.trans G.symm = F by funext p; simp,
      image_union,image_union,← range_comp,← range_comp]
  congr 1
  · refine congrArg range (funext fun t => ?_)
    have ht : 0 ≤ roof t := le_min (by linarith [t.property.1]) (by linarith [t.property.2])
    have he : h (t.val,0) = roof t := max_eq_right ht
    simp [a,b,ridge,base,B,r,he,hd,ht,mul_comm]
  apply Set.EqOn.image_eq
  rintro ⟨x,z⟩ m
  have le : d z ≤ dist (0,z.1,(0:ℝ)) (squash (x,z)) := infDist_le_dist_of_mem (.inr ⟨_,m,rfl⟩)
  simp [squash,Prod.dist_eq,Real.dist_eq] at le
  rw [abs_of_nonneg (le_max_left _ _)] at le
  suffices min (max 0 (x + -h z)) (r z) = min (max 0 (x+r z)) (r z) by simp only [a,b,B,Pi.neg_apply,this]
  unfold r; grind [hh z]

lemma arc {A B C : Space} (b : ¬ Collinear ℝ ({A,B,C} : Set Space)) :
    ∃ H : E ≃ₜ Space, H '' range ridge = L A B ∪ L B C ∧ H '' range base = L A C ∧
      ∀ h t : ℝ, H (h,t,0) = (1-t-h/2) • A + h • B + (t-h/2) • C := by
  have lin := (affineIndependent_iff_linearIndependent_vsub ℝ ![A,B,C] 0).mp
    (affineIndependent_iff_not_collinear_set.mpr b)
  have pair := lin.comp (fun i : Fin 2 => ⟨i.succ,Fin.succ_ne_zero i⟩)
    (fun _ _ e => Fin.succ_injective _ (congrArg Subtype.val e))
  obtain ⟨D,ind⟩ := exists_linearIndependent_cons_of_lt_finrank pair (by simp [Space])
  let w := basisOfLinearIndependentOfCardEqFinrank ind (by simp [Space])
  let c : E ≃ₜ (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.2.2,p.1,p.2.1-p.1/2]
      invFun := fun q => (q 1,q 2+q 1/2,q 0)
      left_inv := by intro p; simp
      right_inv := by intro q; ext i; fin_cases i <;> simp }
  let H := c.trans (w.equivFun.symm.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight A))
  have e (h t : ℝ) : H (h,t,0) = (1-t-h/2) • A + h • B + (t-h/2) • C := by
    change w.equivFun.symm ![0,h,t-h/2] + A = _
    rw [Module.Basis.equivFun_symm_apply,Fin.sum_univ_three]
    simp only [w,coe_basisOfLinearIndependentOfCardEqFinrank]
    change (0:ℝ) • D + h • (B-A) + (t-h/2) • (C-A) + A = _
    module
  have u (s : ℝ) : edge A B s = H (s,s/2,0) := by rw [e,edge]; module
  have v (s : ℝ) : edge C B s = H (s,1-s/2,0) := by rw [e,edge]; module
  have w (s : ℝ) : edge A C s = H (0,s,0) := by simp [e,edge]
  rw [Lrev B C]
  refine ⟨H,?_,?_,e⟩ <;> apply Set.ext <;> refine H.surjective.forall.mpr ?_ <;>
    rintro ⟨x,t,z⟩ <;> rw [H.injective.mem_set_image] <;>
    simp [L,mem_image,Time,ridge,base,u,v,w,H.injective.eq_iff,roof] <;> grind

lemma ear {A B C : Space} (b : ¬ Collinear ℝ ({A,B,C} : Set Space)) (S : Set Space) (c : IsCompact S)
    (free : ∀ p ∈ S, p ∈ T A B C → p=A ∨ p=C)
    (done : Easy (L A C ∪ S)) : Easy ((L A B ∪ L B C) ∪ S) := by
  obtain ⟨H,r,s,e⟩ := arc b
  have fr (t h : ℝ) (lo : 0 ≤ h) (hi : h ≤ roof t)
      (m : (h,t,(0:ℝ)) ∈ H.symm '' S) : roof t = 0 := by
    rw [Homeomorph.image_symm,mem_preimage] at m
    obtain ⟨u,v⟩ := le_min_iff.mp hi
    have w := free _ m ⟨1-t-h/2,h,t-h/2,by linarith,lo,by linarith,by ring,e h t⟩
    rw [← show H (0,0,0) = A by simp [e],← show H (0,1,0) = C by simp [e]] at w
    simp only [H.injective.eq_iff,Prod.mk.injEq] at w
    unfold roof; grind
  obtain ⟨G,g⟩ := dropRoof _ (c.image H.symm.continuous) fr
  rw [Homeomorph.image_symm] at g
  obtain ⟨K,k⟩ := done
  refine ⟨H.symm.trans (G.trans (H.trans K)),?_⟩
  change (K ∘ H ∘ G ∘ H.symm) '' _ = _
  rw [← r,image_comp,image_comp,image_comp,image_union,Homeomorph.image_symm,H.injective.preimage_image,
    g,image_union,s,H.surjective.image_preimage,k]

open Real in
lemma tri {A B C : Space} (b : ¬ Collinear ℝ ({A,B,C} : Set Space)) :
    Easy (L A B ∪ L B C ∪ L C A) := by
  obtain ⟨H,r,s,_⟩ := arc b
  have inc : StrictMono (fun x : ℝ => x*|x|) := by
    intro x y h
    simp only [abs_eq_max_neg,max_def]; split_ifs <;> nlinarith
  have sur : Function.Surjective (fun x : ℝ => x*|x|) := by
    intro x
    rcases le_total 0 x with h|h
    · exact ⟨√x, by simp [abs_of_nonneg (sqrt_nonneg _),mul_self_sqrt h]⟩
    exact ⟨-√(-x),by simp [abs_of_nonneg (sqrt_nonneg _),mul_self_sqrt (neg_nonneg.mpr h)]⟩
  let q := (StrictMono.orderIsoOfSurjective _ inc sur).toHomeomorph
  have cr : Continuous roof := by unfold roof; fun_prop
  let shear : E ≃ₜ E :=
    { toFun := fun p => ((p.1+roof ((p.2.1+1)/2))/2,(p.2.1+1)/2,p.2.2)
      invFun := fun p => (2*p.1-roof p.2.1,2*p.2.1-1,p.2.2)
      left_inv := by intro p; simp; ring_nf
      right_inv := by intro p; simp }
  let F := (q.prodCongr (q.prodCongr (Homeomorph.refl ℝ))).trans shear
  let J := coordinates.trans (F.trans H)
  refine ⟨J.symm,?_⟩
  rw [Homeomorph.image_symm,Set.preimage_eq_iff_eq_image J.bijective,Lrev C A,←r,←s,←image_union]
  change H '' _ = (H ∘ F ∘ coordinates) '' _
  rw [image_comp,H.injective.image_injective.eq_iff,image_comp,←Set.preimage_eq_iff_eq_image F.bijective]
  ext ⟨x,y,z⟩
  let t := (y*|y|+1)/2
  have signed (a : ℝ) : abs (a * |a|) = a^2 := by rw [abs_mul,abs_abs,← sq,sq_abs]
  rw [roundCircle,← range_comp]
  change (((x*|x|+roof t)/2,t,z) ∈ range ridge ∪ range base) ↔ (x,y,z) ∈ range (fun a : ℝ => (cos a,sin a,0))
  simp [Time,ridge,base,t]
  constructor
  · intro a
    have n : x^2+y^2=1 := by grind [signed x,signed y,roof,abs_eq_max_neg]
    let w : ℂ := ⟨x,y⟩
    have nw : ‖w‖ = 1 := by rw [Complex.norm_def,Complex.normSq_apply]; simp [w,← sq,n]
    exact ⟨w.arg,by simpa [nw] using w.norm_mul_cos_arg,
      by simpa [nw] using w.norm_mul_sin_arg,by grind⟩
  rintro ⟨u,rfl,rfl,rfl⟩
  grind [cos_sq_add_sin_sq u,signed (cos u),signed (sin u),roof,abs_eq_max_neg]

def Hit (A B C D E : Space) := ∃ p ∈ L D E, p ∈ T A B C

lemma start (A B : Space) : A ∈ L A B := ⟨0,by simp,by simp [edge]⟩
lemma finish (A B : Space) : B ∈ L A B := ⟨1,by simp,by simp [edge]⟩

lemma splitL {A B C : Space} (a : A ∉ L B C) (c : C ∉ L A B)
    (h : Collinear ℝ ({A,B,C} : Set Space)) : L A B ∪ L B C = L A C := by
  rw [seg] at a c
  rcases h.wbtw_or_wbtw_or_wbtw with ⟨t,⟨l,r⟩,rfl⟩|m|m
  · have e := congrArg ((AffineMap.lineMap A C : ℝ →ᵃ[ℝ] Space) '' ·) (Icc_union_Icc_eq_Icc l r)
    rw [image_union,←segment_eq_Icc l,←segment_eq_Icc r,←segment_eq_Icc (l.trans r),
      image_segment,image_segment,image_segment] at e
    simpa only [seg,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one] using e
  · exact (c m.symm.mem_segment).elim
  exact (a m.symm.mem_segment).elim

lemma baseT {A B C : Space} : L A C ⊆ T A B C := by
  rintro _ ⟨t,⟨l,r⟩,rfl⟩
  exact ⟨1-t,0,t,sub_nonneg.mpr r,le_rfl,l,by ring,by simp [edge]⟩

lemma flipT {A B C : Space} : T A B C ⊆ T C B A := by
  rintro _ ⟨a,b,c,u,v,w,n,rfl⟩
  exact ⟨c,b,a,w,v,u,by linarith,by abel⟩

lemma clear {A B C D E : Space} (h : ¬ Hit A B C D E) : Disjoint (L A C) (L D E) :=
  disjoint_left.mpr fun p t u => h ⟨p,u,baseT t⟩

lemma edgeSep {A B C D : Space} (d : Disjoint (L A B) (L C D)) :
    ∃ (H : Space →L[ℝ] ℝ) (s : ℝ), (∀ x ∈ L A B, H x < s) ∧ ∀ x ∈ L C D, s < H x := by
  have cv (P Q : Space) : Convex ℝ (L P Q) := by rw [seg]; exact convex_segment _ _
  obtain ⟨H,s,t,a,b,c⟩ := geometric_hahn_banach_compact_closed (cv A B) (compactL A B)
    (cv C D) (compactL C D).isClosed d
  exact ⟨H,s,a,fun x hx => b.trans (c x hx)⟩

lemma low {A B C X : Space} {H : Space →L[ℝ] ℝ}
    (b : H X < H B) (c : H X < H C) (t : X ∈ T A B C) : H A < H X ∨ X = A := by
  by_contra! ⟨a,ne⟩
  obtain ⟨i,j,k,hi,hj,hk,n,e⟩ := t
  have z : H X = i*H A + j*H B + k*H C := by simpa using congrArg H e
  have h : j=0 ∧ k=0 := by constructor <;> nlinarith [congrArg (· * H X) n]
  exact ne (by simpa [h.1,h.2,show i=1 by linarith [h.1,h.2]] using e)

lemma outside {A B C D p : Space} (d : D ∉ T A B C) (dis : Disjoint (L A B) (L C D))
    (h : p ∈ L C D) (u : p ∈ T A B C) : p = C := by
  obtain ⟨t,⟨ht,_⟩,rfl⟩ := h
  rcases ht.eq_or_lt with e|e
  · rw [← e]; simp [edge]
  obtain ⟨a,b,c,ha,hb,hc,n,p⟩ := u
  have g : a+b ≤ t := by
    obtain ⟨H,s,l,r⟩ := edgeSep dis
    have z := congrArg H p
    simp only [edge,map_add,map_smul,smul_eq_mul] at z
    nlinarith [l A (start _ _),l B (finish _ _),r C (start _ _),r D (finish _ _),
      congrArg (· * H C) n]
  exfalso
  refine d ⟨a/t,b/t,1-(a+b)/t,by positivity,by positivity,
    sub_nonneg.mpr ((div_le_one e).mpr g),by rw [←add_div];ring,?_⟩
  apply smul_right_injective Space e.ne'
  simp only [smul_add,smul_smul,mul_sub,mul_one,mul_div_cancel₀ _ e.ne']
  rw [eq_sub_of_add_eq' p,show c=1-a-b by linarith]; module

lemma trim {A B C D E : Space} (x : Disjoint (L A B) (L C D))
    (y : Disjoint (L B C) (L E A)) (d : D ∉ T A B C) (e : E ∉ T A B C)
    (S : Set Space) (c : IsCompact S) (f : ∀ p ∈ S, p ∉ T A B C)
    (done : Easy (L A C ∪ (L C D ∪ S ∪ L E A))) :
    Easy (L A B ∪ L B C ∪ (L C D ∪ S ∪ L E A)) := by
  by_cases h : Collinear ℝ ({A,B,C} : Set Space)
  · rwa [splitL (disjoint_right.mp y (finish _ _)) (disjoint_right.mp x (start _ _)) h]
  apply ear h _ (((compactL _ _).union c).union (compactL _ _)) _ done
  rintro p ((u|u)|u) t
  · exact .inr (outside d x u t)
  · exact (f p u t).elim
  exact .inl (outside (fun g => e (flipT g)) (by rwa [Lrev C B,Lrev A E])
    (by rwa [Lrev A E]) (flipT t))

lemma quad {A B C D : Space} (x : Disjoint (L A B) (L C D)) (y : Disjoint (L B C) (L D A)) :
    Easy (L A B ∪ L B C ∪ (L C D ∪ L D A)) := by
  wlog f : D ∉ T A B C generalizing A B C D
  · obtain ⟨H,m,l,rh⟩ := edgeSep y.symm
    have g : A ∉ T B C D := by
      intro t
      have ne : A ≠ D := fun e => disjoint_left.mp x (start _ _) (e.symm ▸ finish C D)
      have u := low (H:=H) (t:=not_not.mp f)
      have v := low (H:=H) (t:=flipT t)
      grind [start,finish]
    simpa only [union_assoc,union_left_comm,union_comm] using this y x.symm g
  rw [← union_empty (L C D)]
  apply trim x y f f _ isCompact_empty (by simp)
  rw [union_empty,← union_assoc]
  apply tri
  intro h
  obtain m|m|m := h.wbtw_or_wbtw_or_wbtw
  · exact disjoint_left.mp y (finish _ _) (by rw [Lrev,seg]; exact m.mem_segment)
  · exact f (baseT (by rw [Lrev,seg]; exact m.mem_segment))
  exact disjoint_left.mp x (start _ _) (by rw [Lrev,seg]; exact m.mem_segment)

lemma pent {A B C D E : Space} (p : Disjoint (L A B) (L C D)) (q : Disjoint (L B C) (L D E))
    (r : Disjoint (L C D) (L E A)) (s : Disjoint (L D E) (L A B))
    (t : Disjoint (L E A) (L B C)) :
    Easy (L A B ∪ L B C ∪ (L C D ∪ L D E ∪ L E A)) := by
  wlog f : ¬ Hit A B C D E generalizing A B C D E
  · obtain ⟨H,m,l,rh⟩ := edgeSep s.symm
    have g : ¬ Hit C D E A B := by
      rintro ⟨y,hy,b⟩
      obtain ⟨x,hx,a⟩ := not_not.mp f
      have u := low (H:=H) (t:=b)
      have v := low (H:=-H) (t:=flipT a)
      simp only [neg_apply,neg_lt_neg_iff] at v
      grind [start,finish]
    simpa only [union_assoc,union_left_comm,union_comm] using this r s t p q g
  apply trim p t.symm (fun a => f ⟨_,start _ _,a⟩) (fun a => f ⟨_,finish _ _,a⟩) _ (compactL _ _)
    (fun a b c => f ⟨a,b,c⟩)
  simpa only [union_assoc,union_left_comm,union_comm] using quad (clear f) r

lemma Knotted.edges {v : V6} (tr : Knotted v) (i j : Fin 6) (n : i ≠ j ∧ j+1 ≠ i ∧ i+1 ≠ j) :
    Disjoint (L (v i) (v (i+1))) (L (v j) (v (j+1))) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
  have m := congrArg Prod.fst (tr.1 ((canon_eq v i ⟨s,hs⟩).trans
    (e.symm.trans (canon_eq v j ⟨t,ht⟩).symm)))
  grind [canon]

theorem Knotted.rotate {v : V6} (h : Knotted v) (k : Fin 6) : Knotted (fun i => v (i+k)) := by
  let φ := (Equiv.addRight k).prodCongr (Equiv.refl EdgeTime)
  have e : polygonMap (fun i => v (i+k)) = polygonMap v ∘ φ := by
    funext p; simp [polygonMap,φ,add_right_comm]
  rw [Knotted,e,φ.surjective.range_comp]
  exact ⟨h.1.comp φ.injective,h.2⟩

def Pierced (v : V6) := Hit (v 0) (v 1) (v 2) (v 3) (v 4) ∨ Hit (v 0) (v 1) (v 2) (v 4) (v 5)

theorem piercedK {v : V6} (tr : Knotted v) : Pierced v := by
  by_contra fail
  obtain ⟨x,y⟩ := not_or.mp fail
  apply tr.2
  rw [polygon_trace]
  convert trim (tr.edges 0 2 (by decide)) (tr.edges 1 5 (by decide)) (fun a => x ⟨_,start _ _,a⟩)
    (fun a => y ⟨_,finish _ _,a⟩) _ ((compactL (v 3) (v 4)).union (compactL (v 4) (v 5))) ?_ ?_ using 1
  · ext z
    norm_num [Fin.exists_fin_succ,L,or_assoc]
  · exact fun p u a => u.elim (fun l => x ⟨p,l,a⟩) (fun l => y ⟨p,l,a⟩)
  convert pent (clear x) (tr.edges 2 4 (by decide)) (tr.edges 3 5 (by decide)) (clear y).symm
    (tr.edges 5 2 (by decide)) using 1
  ac_rfl

theorem allPierced {v : V6} (h : Knotted v) (k : Fin 6) :
    Pierced (fun i => v (i+k)) := piercedK (h.rotate k)

end Tame.Direct
end

end
