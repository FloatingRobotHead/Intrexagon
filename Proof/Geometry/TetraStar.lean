module
public import ChartPatch
public import FaceChain
public import FaceBoundary
public import SimpleCycle
public import Triangulate

@[expose] public section
namespace WeakSakuma
open Set

theorem triangle_normal {V : Type} (v : V → R3) (S : Set V) (h : S.ncard = 3) :
    ∃ (L : R3 →ₗ[ℝ] ℝ) (c : ℝ), L ≠ 0 ∧ ∀ i ∈ S, L (v i) = c := by
  obtain ⟨i,j,k,_,_,_,rfl⟩ := ncard_eq_three.mp h
  obtain ⟨p,hp⟩ := PlaneTest.contains (v i) (v j - v i) (v k - v i)
  refine ⟨p.L,p.c,p.ne,?_⟩
  intro a ha
  apply sub_eq_zero.mp
  change p.eval (v a) = 0
  simp only [mem_insert_iff,mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · simpa using hp 0 0
  · simpa using hp 1 0
  simpa using hp 0 1

end WeakSakuma

namespace WeakSakuma.Presentation.Rise.Triangulation
open Set Function Topology Filter Tower Radial
noncomputable section

variable {F : Domain → R3} {f : StandardDisk → R3}
    {R : ℝ} {P : Presentation F R} {H : P.Rise f} (D : H.Triangulation)

def extra (x : H.B.X) : Set D.V :=
  {i | x ∉ D.star i ∧ ∃ y ∈ D.star i, ∀ j, x ∈ D.star j → y ∈ D.star j}

theorem in_star_iff (x : H.B.X) (i : D.V) :
    x ∈ D.star i ↔ (D.e.symm x).val i ≠ 0 :=
  D.asLoop.in_star_iff x i

theorem mark_bd {W : Set D.V} {B : Set H.B.X}
    (bd : ∀ x, D.e x ∈ B ↔ ∀ i, x.val i ≠ 0 → i ∈ W) (x : H.B.X) :
    x ∈ B ↔ {i | x ∈ D.star i} ⊆ W := by
  have h := bd (D.e.symm x)
  rw [D.e.apply_symm_apply] at h
  rw [h]
  exact ⟨fun a i hi => a i ((D.in_star_iff x i).mp hi),
    fun a i hi => a ((D.in_star_iff x i).mpr hi)⟩

theorem fourth {x y : H.B.X} (card : {i | x ∈ D.star i}.ncard = 3)
    (sub : ∀ j, x ∈ D.star j → y ∈ D.star j)
    {i : D.V} (missing : x ∉ D.star i) (hit : y ∈ D.star i) :
    {j | y ∈ D.star j} = insert i {j | x ∈ D.star j} := by
  symm
  refine eq_of_subset_of_ncard_le ?_ ?_
  · exact insert_subset_iff.mpr ⟨hit,fun ⦃j⦄ => sub j⟩
  rw [ncard_insert_of_notMem (show i ∉ {j | x ∈ D.star j} from missing),card,
    show {j | y ∈ D.star j} = {j | (D.e.symm y).val j ≠ 0} from Set.ext (D.in_star_iff y)]
  exact D.dim _

theorem stars_near (x : H.B.X) :
    {y | ∀ i, x ∈ D.star i → y ∈ D.star i} ∈ 𝓝 x := by
  change ∀ᶠ y in 𝓝 x, ∀ i, x ∈ D.star i → y ∈ D.star i
  apply eventually_all.mpr
  intro i
  by_cases h : x ∈ D.star i
  · have g : ∀ᶠ y in 𝓝 x, y ∈ D.star i := (D.K.star_open D.e i).mem_nhds h
    exact g.mono (fun _ hy _ => hy)
  exact Eventually.of_forall (fun _ a => (h a).elim)

variable {v : D.V → R3} {x : H.B.X} {L : R3 →ₗ[ℝ] ℝ} {c : ℝ}

theorem projected_height
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (L : R3 →ₗ[ℝ] ℝ) (c : ℝ) (y : H.B.X) :
    L (P.e (H.r.q y)) - c = ∑ i, (D.e.symm y).val i * (L (v i) - c) := by
  have eq := aff (D.e.symm y)
  rw [D.e.apply_symm_apply] at eq
  rw [eq,map_sum]
  simp only [map_smul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    D.K.total _ (D.e.symm y).property,one_mul]

theorem triangle_height
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (flat : ∀ i, x ∈ D.star i → L (v i) = c) :
    L (P.e (H.r.q x)) = c := by
  apply sub_eq_zero.mp
  rw [D.projected_height aff L c x]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : (D.e.symm x).val i = 0
  · rw [hi,zero_mul]
  rw [flat i ((D.in_star_iff x i).mpr hi),sub_self,mul_zero]

theorem extra_direction (cf : Continuous F) (hx : x ∈ H.interiorSet)
    (aff : ∀ p : ↥D.K.points, P.e (H.r.q (D.e p)) = ∑ i, p.val i • v i)
    (nz : L ≠ 0) (flat : ∀ i, x ∈ D.star i → L (v i) = c) :
    ∃ i ∈ D.extra x, c < L (v i) := by
  have near := (L.isOpenMap_of_finiteDimensional (LinearMap.surjective_iff_ne_zero.mpr nz)).image_mem_nhds
    (H.projection_open cf hx (D.stars_near x))
  erw [D.triangle_height aff flat] at near
  obtain ⟨_,pos,_,⟨y,hy,rfl⟩,rfl⟩ := (eventually_mem_set.mpr near).exists_gt
  have h : 0 < L (P.e (H.r.q y)) - c := sub_pos.mpr pos
  rw [D.projected_height aff L c y,← Finset.sum_const_zero (s := Finset.univ (α := D.V))] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_of_sum_lt h
  have m := D.K.nonneg _ (D.e.symm y).property i
  have gt := sub_pos.mp (pos_of_mul_pos_right hi m)
  exact ⟨i,⟨fun h => gt.ne' (flat i h),y,pos_of_mul_pos_left hi (sub_nonneg.mpr gt.le),hy⟩,gt⟩

end
end WeakSakuma.Presentation.Rise.Triangulation
end
