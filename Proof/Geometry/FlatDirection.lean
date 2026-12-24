module
public import FrameMotion

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {x y z : (V → ℝ) × (V → ℝ)} {u : Orientation V} {v : V → R3}

private theorem flat_chord {i j k : V} (jk : j ≠ k)
    {T : Finset V} (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) :
    combine v (y.2 - x.2) = (y.1 j - x.1 j) • (v j - v i) + y.1 k • (v k - v i) := by
  rw [combine_sub,← hy.2.2,← hx.2.2,displacement v jk hx.1 hy.1,xk,sub_zero]

private theorem flat_ray {i j k l : V} {T : Finset V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ok : admissible K W {i,j,k} T) (ok' : admissible K W {i,j,l} T)
    (ht : T.card = 3) (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) (xy : x ≠ y) :
    Tangent x.2 (y.2 - x.2) ∧
      dot (normalAt u v {i,j,k}) (combine v (y.2 - x.2)) = 0 ∧
      dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2)) ≠ 0 := by
  have hs : ({i,j,k} : Finset V).card = 3 := by simp [ij,ik,jk]
  have yk : y.1 k ≠ 0 := fun eq =>
    xy (pair_eq gen ok hs ht (i := k) (by simp) hx hy (xk.trans eq.symm))
  have flat := (left_zero gen ok hs ht hx (i := k) (by simp) xk).2
  have base : i ≠ j ∧ i ≠ l ∧ i ≠ k := ⟨ij,il,ik⟩
  have det : vol (v j - v i) (v l - v i) (v k - v i) ≠ 0 :=
    gen ⟨j,l,k,i,i,i,ok.2.2.1 (by simp),ok'.2.2.1 (by simp),ok.2.2.1 (by simp),
      jl,jk,kl.symm,base,base,base⟩
  have ray := core_diff hx.2.1 hy.2.1
  refine ⟨⟨ray.1,fun m hm => ray.2 m (fun h => flat _ h hm)⟩,?_,?_⟩
  · rw [normalAt_eq u v ij ik jk,flat_chord jk hx hy xk,plane_pairing]
    rw [vol_repeat,mul_zero]
  · rw [normalAt_eq u v ij il jl,flat_chord jk hx hy xk,plane_pairing]
    exact mul_ne_zero (mul_ne_zero (inj.ne ij il jl ok'.1) yk) det

theorem flat_direction {i j k l a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (il : i ≠ l) (jl : j ≠ l) (kl : k ≠ l)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) (ok' : admissible K W {i,j,l} {a,b,c})
    (hx : x ∈ facePair K v {i,j,k} {a,b,c}) (hy : y ∈ facePair K v {i,j,k} {a,b,c})
    (hx' : x ∈ facePair K v {i,j,l} {a,b,c}) (hz : z ∈ facePair K v {i,j,l} {a,b,c})
    (xy : x ≠ y) (xz : x ≠ z) :
    ∃ A : V → ℝ, Tangent x.2 A ∧ Positive u v {i,j,k} A ∧ Positive u v {i,j,l} A := by
  have ht : ({a,b,c} : Finset V).card = 3 := by simp [ab,ac,bc]
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  obtain ⟨ty,yk,yl⟩ := flat_ray inj gen ij ik jk il jl kl ok ok' ht hx hy xk xy
  obtain ⟨tz,zl,zk⟩ := flat_ray inj gen ij il jl ik jk kl.symm ok' ok ht hx' hz xl xz
  let r := dot (normalAt u v {i,j,l}) (combine v (y.2 - x.2))
  let s := dot (normalAt u v {i,j,k}) (combine v (z.2 - x.2))
  refine ⟨r • (y.2 - x.2) + s • (z.2 - x.2),⟨?_,?_⟩,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,ty.1,tz.1,mul_zero,add_zero]
  · intro m h
    simp only [Pi.add_apply,Pi.smul_apply,ty.2 m h,tz.2 m h,smul_zero,add_zero]
  · rw [Positive,mix_combine,dot_combo,yk,mul_zero,zero_add]
    exact mul_self_pos.mpr zk
  · rw [Positive,mix_combine,dot_combo,zl,mul_zero,add_zero]
    exact mul_self_pos.mpr yl

end
end WeakSakuma.Position
end
