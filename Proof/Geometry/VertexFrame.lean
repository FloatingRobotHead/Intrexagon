module
public import FlatDirection

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T S' T' : Finset V} {x y z : (V → ℝ) × (V → ℝ)}
    {u : Orientation V} {v : V → R3}

private theorem bent_direction {i j k a b c : V}
    (inj : u.Coherent K) (gen : Generic W v)
    (ij : i ≠ j) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ok : admissible K W {i,j,k} {a,b,c}) {p : V → ℝ} (hi : p i ≠ 0) (hj : p j ≠ 0) :
    ∃ A : V → ℝ, Tangent p A ∧ Positive u v {a,b,c} A := by
  let r := dot (normalAt u v {a,b,c}) (v j - v i)
  have rn : r ≠ 0 := normal_edge_ne inj gen ok (by simp) (by simp) ij ab ac bc
  let A : V → ℝ := fun n => (if n = j then r else 0) - (if n = i then r else 0)
  have tan : Tangent p A := by
    refine ⟨by simp [A,Finset.sum_sub_distrib],?_⟩
    intro n hn
    have ni : n ≠ i := fun e => hi (e ▸ hn)
    have nj : n ≠ j := fun e => hj (e ▸ hn)
    simp [A,ni,nj]
  have move : combine v A = r • (v j - v i) := by
    simp [A,combine,sub_smul,ite_smul,Finset.sum_sub_distrib,smul_sub]
  refine ⟨A,tan,?_⟩
  have scale (x y : R3) : dot x (r • y) = r * dot x y := by
    rw [dot,map_smul,dotProduct_smul]; rfl
  unfold Positive
  rw [move,scale]
  exact mul_self_pos.mpr rn

private theorem negative_product {s t a b A B d m n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (areas : A * B < 0) (hd : d ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (left : a * s = A * d * m) (right : b * t = B * d * n) :
    s * t < 0 := by
  have neg : (a * b) * (s * t) < 0 := by
    calc
      _ = (a * s) * (b * t) := by ring
      _ = A * B * (d^2 * (m * n)) := by rw [left,right]; ring
      _ < 0 := mul_neg_of_neg_of_pos areas (mul_pos
        (sq_pos_of_ne_zero hd) (mul_pos hm hn))
  exact neg_of_mul_neg_right neg (mul_nonneg ha hb)

private theorem left_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : S ≠ S')
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    (∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F) ∧
      pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
  obtain ⟨rfl,i,j,k,l,rfl,rfl,ij,ik,jk,il,jl,kl,xi,xj⟩ :=
    shared_edge gen ok hs ht hs' ht' diff hx hx'
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp ht
  obtain ⟨A,ta,pa⟩ := bent_direction inj gen ij ab ac bc ok xi xj
  obtain ⟨B,tb,pb,pb'⟩ := flat_direction inj gen ij ik jk il jl kl ab ac bc ok ok'
    hx hy hx' hz xy xz
  refine ⟨⟨(A,B),⟨ta,tb,pa,pb⟩,⟨ta,tb,pa,pb'⟩⟩,?_⟩
  have xk := hx'.1.2 k (by simp [Ne.symm ik,Ne.symm jk,kl])
  have xl := hx.1.2 l (by simp [Ne.symm il,Ne.symm jl,Ne.symm kl])
  exact negative_product (K.nonneg _ hy.1.1 k) (K.nonneg _ hz.1.1 l)
    (inj.adj ij ik jk il jl kl ok.1 ok'.1)
    (normal_edge_ne inj gen (i := i) (j := j) ok (by simp) (by simp) ij ab ac bc)
    (pair_motion_pos gen ok hs ht hx hy xy)
    (pair_motion_pos gen ok' hs' ht hx' hz xz)
    (pairSign_identity u v ij ik jk ht hx hy xk)
    (pairSign_identity u v ij il jl ht hx' hz xl)

theorem vertex_frame (inj : u.Coherent K) (gen : Generic W v)
    (ok : admissible K W S T) (ok' : admissible K W S' T') (hs : S.card = 3)
    (ht : T.card = 3) (hs' : S'.card = 3) (ht' : T'.card = 3) (diff : (S,T) ≠ (S',T'))
    (hx : x ∈ facePair K v S T) (hy : y ∈ facePair K v S T)
    (hx' : x ∈ facePair K v S' T') (hz : z ∈ facePair K v S' T')
    (xy : x ≠ y) (xz : x ≠ z) :
    (∃ F : Coords V, Frame u v S T x F ∧ Frame u v S' T' x F) ∧
      pairSign u v S T x y * pairSign u v S' T' x z < 0 := by
  by_cases l : S = S'
  · have r : T ≠ T' := fun e => diff (Prod.ext l e)
    obtain ⟨⟨F,a,b⟩,h⟩ := left_frame inj gen ok.flip ok'.flip ht hs ht' hs' r (flip_pair hx) (flip_pair hy)
      (flip_pair hx') (flip_pair hz) (fun e => xy (Prod.swap_injective e))
      (fun e => xz (Prod.swap_injective e))
    rw [pairSign_swap _ _ _ _ _ _ hx.2.2 hy.2.2,pairSign_swap _ _ _ _ _ _ hx'.2.2 hz.2.2,
      neg_mul_neg] at h
    exact ⟨⟨F.swap,⟨a.2.1,a.1,a.2.2.2,a.2.2.1⟩,⟨b.2.1,b.1,b.2.2.2,b.2.2.1⟩⟩,h⟩
  exact left_frame inj gen ok ok' hs ht hs' ht' l hx hy hx' hz xy xz

end
end WeakSakuma.Position
end
