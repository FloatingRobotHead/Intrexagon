module

public import Intrexagon.Corollaries.DirectHull
public import Intrexagon.Corollaries.FaryMilnor
public import Intrexagon.Corollaries.ConeAngles
public import Intrexagon.MainTheorem
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Analysis.Convex.Topology


/-!
# Second hull and six plane contacts

This module collects the following parts of the argument:
- ClassicKnots
- PolygonHull
- FaryProjection
- KnotComplement
- HeightCorollaries
- HullComponents
- ConeCertificate
- PlaneCorollaries
- SixPoints
- BridgeBound
-/

/-! ## Classic Knots -/

section
-- BEGIN ORIGINAL: ClassicKnots


@[expose] public section

namespace Tame.ClassicalKnots
open Set Direct
noncomputable section

theorem second_hull (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    (Hull.secondHull K).Nonempty := Hull.from_statement tame_intrexagon_complete K tame kn

theorem second_hull_segment (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1, edge P Q u ∈ Hull.secondHull K := by
  obtain ⟨_,_,_,_,P,Q,w,h⟩ := Hull.of_six_points (tame_intrexagon_complete K tame kn)
  exact ⟨P,Q,w.1,h⟩

private theorem plane_through_pair (u v : Space) :
    ∃ G : Space →ₗ[ℝ] ℝ, G ≠ 0 ∧ G u = 0 ∧ G v = 0 := by
  let w : Bool → Space := fun i => if i then u else v
  let M := Submodule.span ℝ (range w)
  have proper : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v := w) eq
    norm_num [Space, finrank_euclideanSpace] at dim
  obtain ⟨G, gn, sub⟩ := M.exists_le_ker_of_lt_top proper
  exact ⟨G, gn, sub (Submodule.subset_span ⟨true,rfl⟩),
    sub (Submodule.subset_span ⟨false,rfl⟩)⟩


private theorem halfPlane {v : V6} (tr : TrefoilHexagon v) :
    ∃ (H : Form) (s : ℝ), H (v 0)=s ∧ H (v 1)=s ∧ H (v 2)=s ∧
      s < H (v 3) ∧ H (v 4) < s ∧ s < H (v 5) := by
  obtain ⟨H,hn,a,b⟩ := plane_through_pair (v 1-v 0) (v 2-v 0)
  rw [map_sub] at a b
  rcases alt tr hn (sub_self _) a b with ⟨p,q,r⟩|⟨p,q,r⟩
  · exact ⟨H,_,rfl,sub_eq_zero.mp a,sub_eq_zero.mp b,by linarith,by linarith,by linarith⟩
  refine ⟨-H,-H (v 0),?_,?_,?_,?_,?_,?_⟩ <;> simp only [LinearMap.neg_apply] <;> linarith

theorem alternating_plane {v : V6} (tr : TrefoilHexagon v) :
    ∃ (H : Form) (s : ℝ), H ≠ 0 ∧ H (v 0)<s ∧ s<H (v 1) ∧ H (v 2)<s ∧
      s<H (v 3) ∧ H (v 4)<s ∧ s<H (v 5) := by
  obtain ⟨F,a,f0,f1,f2,f3,f4,f5⟩ := halfPlane tr
  obtain ⟨G,b,g3,g4,g5,g0,g1,g2⟩ := halfPlane (tr.rotate 3)
  change G (v 3) = b at g3
  change G (v 4) = b at g4
  change G (v 5) = b at g5
  change b < G (v 0) at g0
  change G (v 1) < b at g1
  change b < G (v 2) at g2
  refine ⟨F-G,a-b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z
    have e := LinearMap.congr_fun z (v 0)
    have h := LinearMap.congr_fun z (v 1)
    simp only [LinearMap.sub_apply,LinearMap.zero_apply] at e h
    linarith
  all_goals simp only [LinearMap.sub_apply]; linarith

private theorem cross {g : ℝ → ℝ} (cg : Continuous g) {a b s : ℝ} (ab : a<b)
    (sign : (g a<s ∧ s<g b) ∨ (g b<s ∧ s<g a)) :
    ∃ x ∈ Ioo a b, g x = s := by
  rcases sign with ⟨l,r⟩|⟨r,l⟩
  · obtain ⟨x,h,e⟩ := intermediate_value_Icc ab.le cg.continuousOn ⟨l.le,r.le⟩
    exact ⟨x,⟨h.1.lt_of_ne (by rintro rfl; linarith),h.2.lt_of_ne (by rintro rfl; linarith)⟩,e⟩
  obtain ⟨x,h,e⟩ := intermediate_value_Icc' ab.le cg.continuousOn ⟨r.le,l.le⟩
  exact ⟨x,⟨h.1.lt_of_ne (by rintro rfl; linarith),h.2.lt_of_ne (by rintro rfl; linarith)⟩,e⟩

/-- Each consecutive pair of crossings is separated by a sample strictly off the plane.
The final sample/arc uses the period-one lift. -/
theorem milnor_six_intersections (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (t x : Fin 6 → ℝ), H ≠ 0 ∧ StrictMono t ∧
      t 5 < t 0+1 ∧ (∀ i, H (K.curve (t i)) ≠ s) ∧
      (∀ i, t i < x i ∧ x i < (if i=5 then t 0+1 else t (i+1))) ∧
      ∀ i, H (K.curve (x i)) = s := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K tame kn
  obtain ⟨H,s,nz,h0,h1,h2,h3,h4,h5⟩ := alternating_plane tr
  simp only [Function.comp_apply] at h0 h1 h2 h3 h4 h5
  let g := fun r => H (K.curve r)
  have cg : Continuous g := H.continuous_of_finiteDimensional.comp K.continuous
  have width : t 5 < t 0+1 := by linarith [(mem 0).1,(mem 5).2]
  have cr (i : Fin 6) : ∃ y ∈ Ioo (t i) (if i=5 then t 0+1 else t (i+1)), g y=s := by
    apply cross cg
    · fin_cases i <;> first | exact width | exact ord (by decide)
    fin_cases i <;> simp [g, K.periodic (t 0)] <;> first | exact Or.inl ⟨by assumption,by assumption⟩ | exact Or.inr ⟨by assumption,by assumption⟩
  choose x hx eq using cr
  refine ⟨H,s,t,x,nz,ord,width,?_,hx,eq⟩
  intro i
  fin_cases i <;> first | apply ne_of_lt; assumption | apply ne_of_gt; assumption
end
end Tame.ClassicalKnots
#print axioms Tame.ClassicalKnots.milnor_six_intersections
-- END ORIGINAL: ClassicKnots
end
end

/-! ## Polygon Hull -/

section
-- BEGIN ORIGINAL: PolygonHull


@[expose] public section

namespace Tame.Hull
open Set

/-- The polygon itself, traversed in six equal time intervals. -/
theorem polygon_second_hull {v : Fin 6 → Space} (tr : TrefoilHexagon v) :
    ∃ K : Knot, range K.curve = range (polygonMap v) ∧
      (∀ i : Fin 6, ∀ s ∈ Icc (0:ℝ) 1,
        K.curve (((i.val:ℝ)+s)/6) = edge (v i) (v (i+1)) s) ∧
      ∃ P Q : Space, Witness v P Q ∧ ∀ u ∈ Icc (0:ℝ) 1, edge P Q u ∈ secondHull K := by
  obtain ⟨K,im,read⟩ := polygon_knot (n:=3) v tr.1
  have read' (i : Fin 6) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      K.curve (((i.val:ℝ)+s)/6) = edge (v i) (v (i+1)) s := by
    simpa only [show ((↑(3:ℕ):ℝ)+3) = 6 by norm_num] using read i s hs
  obtain ⟨P,Q,w⟩ := Direct.arbitrary_hexagon tr
  refine ⟨K,im,read',P,Q,w,?_⟩
  let t : Fin 6 → ℝ := fun i => (i.val:ℝ)/6
  have ord : StrictMono t := by
    intro i j h
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (show i.val < j.val from h)) (by norm_num)
  have width : t 5 < t 0 + 1 := by norm_num [t]
  have eq : K.curve ∘ t = v := by
    funext i
    simpa only [Function.comp_apply,t,add_zero,edge_zero] using read' i 0 ⟨le_rfl,zero_le_one⟩
  exact segment_transfer ord width (by rw [eq]; exact w)
#print axioms polygon_second_hull
end Tame.Hull
-- END ORIGINAL: PolygonHull
end
end

/-! ## Fary Projection -/

section
-- BEGIN ORIGINAL: FaryProjection


@[expose] public section

namespace Tame.Curvature
open Direct InnerProductGeometry Filter Topology
noncomputable section

/-- Fáry's planar-projection bound on the six-point certificate. The linear
projection may be oblique. Each of the six polygon edges must survive it. -/
theorem fary_projected_hexagon {v : V6} (tr : TrefoilHexagon v)
    (P : Space →ₗ[ℝ] Space) (idem : ∀ x, P (P x) = P x)
    (edges : ∀ i, P (v (i+1)) ≠ P (v i)) :
    4 * Real.pi ≤ turn6 (P ∘ v) := by
  let L (t : ℝ) : Space →ₗ[ℝ] Space := P + t • (LinearMap.id - P)
  have f (t : ℝ) (x : Space) : L t x = P x + t • (x - P x) := rfl
  have atZero (x : Space) : L 0 x = P x := by simp [f]
  have inv {t : ℝ} (ht : 0 < t) : Function.Injective (L t) := by
    intro a b e
    rw [f,f] at e
    have w := congrArg P e
    simp only [map_add,map_smul,map_sub,idem,sub_self,smul_zero,add_zero] at w
    rw [w] at e
    have h := add_left_cancel e
    have eq := (smul_right_injective Space ht.ne') h
    exact (sub_left_inj).mp eq
  have bound {t : ℝ} (ht : 0<t) : 4*Real.pi ≤ turn6 (L t ∘ v) :=
    (hexagon_total_curvature (tr.affine (LinearEquiv.ofInjectiveEndo (L t) (inv ht)).toAffineEquiv)).le
  let d (i : Fin 6) (t : ℝ) := L t (v (i+1)) - L t (v i)
  have dc (i : Fin 6) : Continuous (d i) := by unfold d; simp only [f]; fun_prop
  have dn (i : Fin 6) : d i 0 ≠ 0 := by simpa only [d,atZero,sub_ne_zero] using edges i
  have ac (i : Fin 6) : ContinuousAt (fun t => angle (d i t) (d (i+1) t)) 0 :=
    (continuousAt_angle (x := (d i 0,d (i+1) 0)) (dn i) (dn (i+1))).comp (f := fun t => (d i t,d (i+1) t))
      ((dc i).continuousAt.prodMk (dc (i+1)).continuousAt)
  have cont : ContinuousAt (fun t => ∑ i : Fin 6, angle (d i t) (d (i+1) t)) 0 :=
    by fun_prop (disch := first | apply ac | assumption)
  have formula (t : ℝ) : turn6 (L t ∘ v) = ∑ i : Fin 6, angle (d i t) (d (i+1) t) := by
    unfold turn6 d
    simp only [Function.comp_apply,add_assoc,show (1 : Fin 6)+1=2 by decide]
  have lower : 4*Real.pi ≤ ∑ i : Fin 6, angle (d i 0) (d (i+1) 0) := by
    apply ge_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (formula t) ▸ bound ht
  rw [←formula] at lower
  exact lower.trans_eq (by
    have eq : L 0 ∘ v = P ∘ v := funext fun i => atZero (v i)
    rw [eq])
/-- The same six samples give the projection bound in every direction in
which consecutive samples have distinct images. -/
theorem fary_projections_of_knot (K : Knot) (ta : IsTame K)
    (kn : ¬ IsUnknot (Set.range K.curve)) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ (∀ i, t i ∈ Set.Ico 0 1) ∧
      TrefoilHexagon (K.curve ∘ t) ∧ ∀ (P : Space →ₗ[ℝ] Space),
      (∀ x, P (P x) = P x) → (∀ i, P (K.curve (t (i+1))) ≠ P (K.curve (t i))) →
      4 * Real.pi ≤ turn6 (P ∘ K.curve ∘ t) := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K ta kn
  exact ⟨t,ord,mem,tr,fun P idem edges => fary_projected_hexagon tr P idem edges⟩
end
end Tame.Curvature
-- END ORIGINAL: FaryProjection
end
end

/-! ## Knot Complement -/

section
-- BEGIN ORIGINAL: KnotComplement


@[expose] public section
namespace Tame.ClassicalKnots
open Set
private lemma annihilator (u : Space) :
    ∃ H : Space →ₗ[ℝ] ℝ, H ≠ 0 ∧ H u=0 := by
  let w : Unit → Space := fun _ => u
  let M := Submodule.span ℝ (range w)
  have small : M < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    have dim := finrank_le_of_span_eq_top (v:=w) eq
    norm_num [Space,finrank_euclideanSpace] at dim
  obtain ⟨H,nz,sub⟩ := M.exists_le_ker_of_lt_top small
  exact ⟨H,nz,sub (Submodule.subset_span ⟨(),rfl⟩)⟩

theorem polygon_complement_dense {n : ℕ} [NeZero n] (v : Fin n → Space) :
    Dense (range (polygonMap v))ᶜ := by
  choose H nz vanish using fun i : Fin n => annihilator (v (i+1)-v i)
  have onto (i) : Function.Surjective (H i) := LinearMap.surjective_iff_ne_zero.mpr (nz i)
  have dense (i) : Dense ((H i) ⁻¹' ({H i (v i)} : Set ℝ)ᶜ) :=
    (dense_compl_singleton _).preimage ((H i).isOpenMap_of_finiteDimensional (onto i))
  have op (i) : IsOpen ((H i) ⁻¹' ({H i (v i)} : Set ℝ)ᶜ) :=
    isOpen_compl_singleton.preimage (H i).continuous_of_finiteDimensional
  apply (dense_iInter_of_isOpen op dense).mono
  intro x hx
  rintro ⟨⟨i,t⟩,rfl⟩
  have out := mem_iInter.mp hx i
  apply out
  have e := vanish i
  rw [map_sub,sub_eq_zero] at e
  change H i (edge (v i) (v (i+1)) t) = H i (v i)
  simp only [edge,map_add,map_smul,smul_eq_mul,e]
  ring

theorem tame_complement_dense (K : Knot) (ta : IsTame K) : Dense (range K.curve)ᶜ := by
  obtain ⟨n,v,H,_,image⟩ := ta
  have den := (polygon_complement_dense v).preimage H.isOpenMap
  apply den.mono
  intro x hx mem
  exact hx (image ▸ mem_image_of_mem H mem)
end Tame.ClassicalKnots
-- END ORIGINAL: KnotComplement
end
end

/-! ## Height Corollaries -/

section
-- BEGIN ORIGINAL: HeightCorollaries


@[expose] public section
namespace Tame.ClassicalKnots
open Set Direct
noncomputable section

private lemma peak {g : ℝ → ℝ} (cg : Continuous g) {a b c : ℝ}
    (ab : a<b) (bc : b<c) (l : g a<g b) (r : g c<g b) :
    ∃ p ∈ Ioo a c, IsLocalMax g p := by
  obtain ⟨p,hp,best⟩ := isCompact_Icc.exists_isMaxOn ⟨b,ab.le,bc.le⟩ cg.continuousOn
  have hb : g b ≤ g p := best ⟨ab.le,bc.le⟩
  have inside : p ∈ Ioo a c :=
    ⟨hp.1.lt_of_ne (by rintro rfl; linarith),hp.2.lt_of_ne (by rintro rfl; linarith)⟩
  exact ⟨p,inside,best.isLocalMax (Icc_mem_nhds inside.1 inside.2)⟩

/-- A height with three separate local maxima in one period, including for continuous knots. -/
theorem three_height_maxima (K : Knot) (tame : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (p q r : ℝ), H≠0 ∧ p<q ∧ q<r ∧ r<p+1 ∧
      IsLocalMax (H ∘ K.curve) p ∧ IsLocalMax (H ∘ K.curve) q ∧ IsLocalMax (H ∘ K.curve) r := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K tame kn
  obtain ⟨H,s,nz,h0,h1,h2,h3,h4,h5⟩ := alternating_plane tr
  simp only [Function.comp_apply] at h0 h1 h2 h3 h4 h5
  have cg := H.continuous_of_finiteDimensional.comp K.continuous
  have w : t 5 < t 0+1 := by linarith [(mem 0).1,(mem 5).2]
  obtain ⟨p,hp,mp⟩ := peak cg (ord (by decide : (0:Fin 6)<1)) (ord (by decide : (1:Fin 6)<2)) (h0.trans h1) (h2.trans h1)
  obtain ⟨q,hq,mq⟩ := peak cg (ord (by decide : (2:Fin 6)<3)) (ord (by decide : (3:Fin 6)<4)) (h2.trans h3) (h4.trans h3)
  obtain ⟨r,hr,mr⟩ := peak cg (ord (by decide : (4:Fin 6)<5)) w (h4.trans h5)
    (by simpa only [Function.comp_apply,K.periodic (t 0)] using h0.trans h5)
  exact ⟨H,p,q,r,nz,hp.2.trans hq.1,hq.2.trans hr.1,by linarith [hr.2,hp.1],mp,mq,mr⟩
end
end Tame.ClassicalKnots
#print axioms Tame.ClassicalKnots.three_height_maxima
-- END ORIGINAL: HeightCorollaries
end
end

/-! ## Hull Components -/

section
-- BEGIN ORIGINAL: HullComponents


@[expose] public section

namespace Tame.ClassicalKnots
open Set Hull

/-- Every plane meeting the convex hull of a connected set already meets the set. -/
theorem convexHull_subset_secondHull {K : Knot} {C : Set Space} (hc : IsPreconnected C)
    (sub : C ⊆ secondHull K) : convexHull ℝ C ⊆ secondHull K := by
  intro x hx H n
  have h := (hc.image H H.continuous_of_finiteDimensional.continuousOn).convex.linear_preimage H
  have incl : C ⊆ H ⁻¹' (H '' C) := fun y hy => mem_image_of_mem _ hy
  obtain ⟨y,hy,e⟩ := convexHull_min incl h hx
  rw [←e]
  exact sub hy H n

/-- Every connected component of the second hull is convex. -/
theorem second_hull_components_convex (K : Knot) (p : Space) :
    Convex ℝ (connectedComponentIn (secondHull K) p) := by
  by_cases hp : p ∈ secondHull K
  · let C := connectedComponentIn (secondHull K) p
    have inC : p ∈ C := mem_connectedComponentIn hp
    have sub : convexHull ℝ C ⊆ secondHull K :=
      convexHull_subset_secondHull isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    have le : convexHull ℝ C ⊆ C := (convex_convexHull ℝ C).isPreconnected.subset_connectedComponentIn
      (subset_convexHull ℝ C inC) sub
    change Convex ℝ C
    rw [←le.antisymm (subset_convexHull ℝ C)]
    exact convex_convexHull ℝ C
  rw [connectedComponentIn_eq_empty hp]
  exact convex_empty
end Tame.ClassicalKnots
-- END ORIGINAL: HullComponents
end
end

/-! ## Cone Certificate -/

section
-- BEGIN ORIGINAL: ConeCertificate


@[expose] public section
namespace Tame.Curvature
open Set Direct Triangle Model InnerProductGeometry Real Filter Topology
noncomputable section
private lemma orientedCone {v : V6} (tr : TrefoilHexagon v) (hit : Hit (v 0) (v 1) (v 2) (v 3) (v 4)) :
    ∃ o : Space, (∀ i, v i ≠ o) ∧ 4*Real.pi < visual6 v o := by
  obtain ⟨_,⟨t,ht,rfl⟩,i,j,k,hi,hj,hk,n,e⟩ := hit
  obtain ⟨ip,kp,tp,tl,sp⟩ := proper tr ht hi hj hk n e
  let a := i/k
  let u := j/k
  let z := t/k
  let w := (1-t)/k
  have ha := div_pos ip kp
  have hw := div_pos (sub_pos.mpr tl) kp
  have hz := div_pos tp kp
  have nv : Normal (u,z,w,a) := by
    change -(j/k)+t/k+(1-t)/k-i/k=1
    field_simp
    linarith
  have ev : point (v 0) (v 1) (v 3) (v 4) (u,z,w,a) = v 2 := by
    have f : k • v 2 = edge (v 3) (v 4) t - (i • v 0 + j • v 1) := by rw [e]; abel
    calc
      _ = k⁻¹ • (edge (v 3) (v 4) t - (i • v 0 + j • v 1)) := by
        simp only [point,u,z,w,a,div_eq_mul_inv,edge]; module
      _ = v 2 := by rw [← f,inv_smul_smul₀ kp.ne']
  have nd := coeff_normal (v 0) (v 1) (v 3) (v 4) (v 5)
  have ed := point_coeff (X:=v 5) sp
  generalize coeff (v 0) (v 1) (v 3) (v 4) (v 5) = d at nd ed
  obtain ⟨c,x,y,b⟩ := d
  obtain ⟨hb,hc,hu,hr,ht'⟩ := minors tr sp nv nd ev ed ha hw hz
  exact cone_model sp nv nd ev ed ha hb hc hw hz hu hr ht'



theorem hexagon_cone_angle {v : V6} (tr : TrefoilHexagon v) :
    ∃ o : Space, (∀ i, v i ≠ o) ∧ 4*π < visual6 v o := by
  rcases pierced tr with h|h
  · exact orientedCone tr h
  have r : Hit (v 2) (v 1) (v 0) (v 5) (v 4) := by
    obtain ⟨p,l,a,b,c,ha,hb,hc,n,e⟩ := h
    rw [Lrev] at l
    exact ⟨p,l,c,b,a,hc,hb,ha,by linarith,by rw [e]; abel⟩
  obtain ⟨o,nz,rev⟩ := orientedCone (tr.reverse.rotate 4) r
  refine ⟨o,?_,?_⟩
  · intro i
    fin_cases i
    · exact nz 2
    · exact nz 1
    · exact nz 0
    · exact nz 5
    · exact nz 4
    · exact nz 3
  simp only [visual6,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at rev ⊢
  change 4*π < angle (v 2-o) (v 1-o) + (angle (v 1-o) (v 0-o) + (angle (v 0-o) (v 5-o) + (angle (v 5-o) (v 4-o) + (angle (v 4-o) (v 3-o) + angle (v 3-o) (v 2-o))))) at rev
  change 4*π < angle (v 0-o) (v 1-o) + (angle (v 1-o) (v 2-o) + (angle (v 2-o) (v 3-o) + (angle (v 3-o) (v 4-o) + (angle (v 4-o) (v 5-o) + angle (v 5-o) (v 0-o)))))
  rw [angle_comm (v 2-o) (v 1-o),angle_comm (v 1-o) (v 0-o),angle_comm (v 0-o) (v 5-o),angle_comm (v 5-o) (v 4-o),angle_comm (v 4-o) (v 3-o),angle_comm (v 3-o) (v 2-o)] at rev
  linarith only [rev]

/-- Angular length of the radial projection, defined by its spherical polygon sums. -/
def coneAngle (K : Knot) (o : Space) : ENNReal :=
  ⨆ (n : ℕ) (t : Fin (n+3) → ℝ) (_ : StrictMono t) (_ : ∀ i, t i ∈ Ico 0 1),
    ENNReal.ofReal (∑ i, angle (K.curve (t i)-o) (K.curve (t (i+1))-o))

theorem cone_angle (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ o : Space, o ∉ range K.curve ∧ ENNReal.ofReal (4*π) < coneAngle K o := by
  obtain ⟨t,ord,mem,tr⟩ := tame_intrexagon_complete K ta kn
  obtain ⟨p,nz,gt⟩ := hexagon_cone_angle tr
  have cont : ContinuousAt (visual6 (K.curve ∘ t)) p := by
    unfold visual6
    have ac (i : Fin 6) :
        ContinuousAt (fun o => angle ((K.curve ∘ t) i-o) ((K.curve ∘ t) (i+1)-o)) p :=
      (continuousAt_angle (sub_ne_zero.mpr (nz i)) (sub_ne_zero.mpr (nz (i+1)))).comp
        (f:=fun o => ((K.curve ∘ t) i-o,(K.curve ∘ t) (i+1)-o))
        (by fun_prop)
    fun_prop (disch := apply ac)
  have nh : {o | 4*π < visual6 (K.curve ∘ t) o} ∈ 𝓝 p :=
    cont.preimage_mem_nhds (Ioi_mem_nhds gt)
  obtain ⟨o,out,good⟩ := (ClassicalKnots.tame_complement_dense K ta).inter_nhds_nonempty nh
  refine ⟨o,out,lt_of_lt_of_le (b:=ENNReal.ofReal (visual6 (K.curve ∘ t) o)) ?_ ?_⟩
  · exact (ENNReal.ofReal_lt_ofReal_iff ((by positivity : 0<4*π).trans good)).mpr good
  unfold coneAngle
  exact le_iSup_of_le 3 (le_iSup_of_le t (le_iSup_of_le ord (le_iSup_of_le mem le_rfl)))
end
end Tame.Curvature
#print axioms Tame.Curvature.cone_angle
-- END ORIGINAL: ConeCertificate
end
end

/-! ## Plane Corollaries -/

section
-- BEGIN ORIGINAL: PlaneCorollaries


@[expose] public section
namespace Tame.ClassicalKnots
open Set Direct Hull
noncomputable section

/-- Moving the level slightly turns a glancing four-cut witness into four strict signs. -/
private lemma strictLevel {a b c d : ℝ} (w : Wave a b c d) :
    ∃ l h : ℝ, l < h ∧ ∀ s ∈ Ioo l h,
      (s<a ∧ b<s ∧ s<c ∧ d<s) ∨ (a<s ∧ s<b ∧ c<s ∧ s<d) := by
  rcases w with ⟨a0,b0,c0,d0⟩|⟨a0,b0,c0,d0⟩|⟨a0,b0,c0,d0⟩|⟨a0,b0,c0,d0⟩
  · exact ⟨0,min a c,lt_min a0 c0,fun _ hs => .inl ⟨hs.2.trans_le (min_le_left _ _),b0.trans_lt hs.1,hs.2.trans_le (min_le_right _ _),d0.trans_lt hs.1⟩⟩
  · exact ⟨max b d,0,max_lt b0 d0,fun _ hs => .inl ⟨hs.2.trans_le a0,(le_max_left _ _).trans_lt hs.1,hs.2.trans_le c0,(le_max_right _ _).trans_lt hs.1⟩⟩
  · exact ⟨max a c,0,max_lt a0 c0,fun _ hs => .inr ⟨(le_max_left _ _).trans_lt hs.1,hs.2.trans_le b0,(le_max_right _ _).trans_lt hs.1,hs.2.trans_le d0⟩⟩
  exact ⟨0,min b d,lt_min b0 d0,fun _ hs => .inr ⟨a0.trans_lt hs.1,hs.2.trans_le (min_le_left _ _),c0.trans_lt hs.1,hs.2.trans_le (min_le_right _ _)⟩⟩

/-- Every direction admits an open interval of levels crossed on four separate arcs. -/
theorem milnor_four_cuts_every_direction (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve))
    (H : Form) (ne : H≠0) :
    ∃ a b c d l h : ℝ, a<b ∧ b<c ∧ c<d ∧ d<a+1 ∧ l<h ∧ ∀ s ∈ Ioo l h,
      (s<H (K.curve a) ∧ H (K.curve b)<s ∧ s<H (K.curve c) ∧ H (K.curve d)<s) ∨
      (H (K.curve a)<s ∧ s<H (K.curve b) ∧ H (K.curve c)<s ∧ s<H (K.curve d)) := by
  obtain ⟨P,hp⟩ := second_hull K ta kn
  obtain ⟨a,b,c,d,ab,bc,cd,da,w⟩ := hp H ne
  obtain ⟨l,h,lt,test⟩ := strictLevel w
  refine ⟨a,b,c,d,l+H P,h+H P,ab,bc,cd,da,by linarith,?_⟩
  intro s hs
  rcases test (s-H P) ⟨by linarith [hs.1],by linarith [hs.2]⟩ with ⟨p,q,r,t⟩|⟨p,q,r,t⟩
  · left; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  right; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Hull monotonicity under a surjective linear projection, including all plane projections. -/
theorem project_second_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Knot}
    {P : Space} (hp : P ∈ secondHull K) (L : Space →ₗ[ℝ] E) (onto : Function.Surjective L)
    (H : E →ₗ[ℝ] ℝ) (ne : H≠0) :
    ∃ a b c d : ℝ, a<b ∧ b<c ∧ c<d ∧ d<a+1 ∧
      Wave (H (L (K.curve a))-H (L P)) (H (L (K.curve b))-H (L P))
        (H (L (K.curve c))-H (L P)) (H (L (K.curve d))-H (L P)) := by
  apply hp (H.comp L)
  intro e
  apply ne
  ext x
  obtain ⟨y,rfl⟩ := onto x
  exact LinearMap.congr_fun e y
end
end Tame.ClassicalKnots
-- END ORIGINAL: PlaneCorollaries
end
end

/-! ## Six Points -/

section
-- BEGIN ORIGINAL: SixPoints


@[expose] public section

namespace Tame.ClassicalKnots
open Set Direct
/-- A single affine plane contains six pairwise distinct spatial points of the knot. -/
theorem six_distinct_coplanar_points (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ (H : Form) (s : ℝ) (p : Fin 6 → Space), H ≠ 0 ∧ Function.Injective p ∧
      ∀ i, p i ∈ range K.curve ∧ H (p i) = s := by
  obtain ⟨H,s,t,x,nz,_,_,_,arc,cut⟩ := milnor_six_intersections K ta kn
  have order : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h := (arc i.castSucc).2
    have l := (arc i.succ).1
    fin_cases i <;> exact lt_trans (by simpa using h) l
  have width : x 5 < x 0 + 1 := by
    have w : x 5 < t 0 + 1 := by simpa using (arc 5).2
    linarith [(arc 0).1]
  have pair {i j : Fin 6} (h : i < j) : K.curve (x i) ≠ K.curve (x j) := by
    apply Ray.knot_distinct K (order h)
    have l := order.monotone (Fin.zero_le i)
    have r := order.monotone (Fin.le_last j)
    change x j ≤ x 5 at r
    linarith
  refine ⟨H,s,K.curve ∘ x,nz,?_,fun i => ⟨⟨x i,rfl⟩,cut i⟩⟩
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (pair h e).elim
  · exact h
  · exact (pair h e.symm).elim

theorem second_hull_contacts (K : Knot) (ta : IsTame K) (kn : ¬ IsUnknot (range K.curve)) :
    ∃ P Q : Space, P ≠ Q ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ H : Space →ₗ[ℝ] ℝ, H ≠ 0 →
        Hull.Excursions (fun t => H (K.curve t) - H (edge P Q u)) ∨
        Hull.Excursions (fun t => H (edge P Q u) - H (K.curve t)) :=
  Hull.second_hull_contacts tame_intrexagon_complete ta kn
end Tame.ClassicalKnots
-- END ORIGINAL: SixPoints
end
end

/-! ## Bridge Bound -/

section
-- BEGIN ORIGINAL: BridgeBound


@[expose] public section

namespace Tame.ClassicalKnots
open Set Direct

private lemma twoPeaks {g : ℝ → ℝ} (cg : Continuous g) (period : Function.Periodic g 1)
    {a b c d s : ℝ} (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a+1)
    (ha : g a < s) (hb : s < g b) (hc : g c < s) (hd : s < g d) :
    ∃ p q, p < q ∧ q < p+1 ∧ IsLocalMax g p ∧ IsLocalMax g q := by
  have peak {x y z : ℝ} (xy : x<y) (yz : y<z) (l : g x<g y) (r : g z<g y) :
      ∃ p ∈ Ioo x z, IsLocalMax g p := by
    obtain ⟨p,hp,best⟩ := isCompact_Icc.exists_isMaxOn ⟨y,xy.le,yz.le⟩ cg.continuousOn
    have le : g y ≤ g p := best ⟨xy.le,yz.le⟩
    have inside : p ∈ Ioo x z :=
      ⟨hp.1.lt_of_ne (by rintro rfl; linarith),hp.2.lt_of_ne (by rintro rfl; linarith)⟩
    exact ⟨p,inside,best.isLocalMax (Icc_mem_nhds inside.1 inside.2)⟩
  obtain ⟨p,hp,mp⟩ := peak ab bc (ha.trans hb) (hc.trans hb)
  obtain ⟨q,hq,mq⟩ := peak cd da (hc.trans hd) (by rw [period a]; exact ha.trans hd)
  exact ⟨p,q,hp.2.trans hq.1,by linarith [hq.2,hp.1],mp,mq⟩

/-- The height-function form of the nontrivial bridge-number bound. -/
theorem two_height_maxima_every_direction (K : Knot) (ta : IsTame K)
    (kn : ¬ IsUnknot (range K.curve)) (H : Form) (nz : H ≠ 0) :
    ∃ p q : ℝ, p<q ∧ q<p+1 ∧ IsLocalMax (H ∘ K.curve) p ∧ IsLocalMax (H ∘ K.curve) q := by
  obtain ⟨a,b,c,d,l,h,ab,bc,cd,da,lh,all⟩ := milnor_four_cuts_every_direction K ta kn H nz
  obtain ⟨s,ls,sh⟩ := exists_between lh
  have cg := H.continuous_of_finiteDimensional.comp K.continuous
  have per : Function.Periodic (H ∘ K.curve) 1 := fun x => congrArg H (K.periodic x)
  rcases all s ⟨ls,sh⟩ with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · exact twoPeaks cg per bc cd da (by linarith : a+1 < b+1) hb hc hd
      (by simpa only [Function.comp_apply,K.periodic a] using ha)
  exact twoPeaks cg per ab bc cd da ha hb hc hd
end Tame.ClassicalKnots
-- END ORIGINAL: BridgeBound
end
end
