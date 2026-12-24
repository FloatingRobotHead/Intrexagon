module
public import PairSign
public import PairZeros

@[expose] public section
namespace WeakSakuma.Position
open Set Function Tower
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {W : Set V}
    {S T : Finset V} {x y : (V → ℝ) × (V → ℝ)}

theorem normal_cancel (u : Orientation V) (v : V → R3) {A : V → ℝ}
    (s : S.card = 3) (sum : ∑ i, A i = 0) (off : ∀ i ∉ S, A i = 0) :
    dot (normalAt u v S) (combine v A) = 0 := by
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := Finset.card_eq_three.mp s
  rw [combine_base sum off,Finset.sum_pair jk,normalAt_eq u v ij ik jk,
    plane_pairing,vol_repeat,mul_zero]

theorem normal_chord (u : Orientation V) (v : V → R3) {p q : V → ℝ}
    (s : S.card = 3) (hp : p ∈ K.core S) (hq : q ∈ K.core S) :
    dot (normalAt u v S) (combine v q - combine v p) = 0 := by
  rw [← combine_sub]
  exact normal_cancel u v s (core_diff hp hq).1 (core_diff hp hq).2

theorem normal_edge_ne {u : Orientation V} {v : V → R3}
    (inj : u.Coherent K) (gen : Generic W v) {a b c i j : V}
    (ok : admissible K W S {a,b,c}) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    dot (normalAt u v {a,b,c}) (v j - v i) ≠ 0 := by
  rw [normalAt_eq u v ab ac bc,weighted_dot]
  exact mul_ne_zero (inj.ne ab ac bc ok.2.1) (gen.edge_plane ok hi hj ij ab ac bc)

theorem pairSign_identity [DecidableEq V] (u : Orientation V) (v : V → R3)
    {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ht : T.card = 3) (hx : x ∈ facePair K v {i,j,k} T)
    (hy : y ∈ facePair K v {i,j,k} T) (xk : x.1 k = 0) :
    y.1 k * pairSign u v {i,j,k} T x y =
      u.mag i j k * dot (normalAt u v T) (v j - v i) *
        dot (combine v y.1 - combine v x.1) (combine v y.1 - combine v x.1) := by
  have d := displacement v jk hx.1 hy.1
  rw [xk,sub_zero] at d
  rw [pairSign,normalAt_eq u v ij ik jk]
  apply cross3_motion _ _ _ _ _ _ d
  rw [hx.2.2,hy.2.2]
  exact normal_chord u v ht hx.2.1 hy.2.1

theorem pair_motion_pos {v : V → R3} (gen : Generic W v) (ok : admissible K W S T)
    (hs : S.card = 3) (ht : T.card = 3) (hx : x ∈ facePair K v S T)
    (hy : y ∈ facePair K v S T) (ne : x ≠ y) :
    0 < dot (combine v y.1 - combine v x.1) (combine v y.1 - combine v x.1) := by
  apply dot_pos
  intro z
  have eq := (sub_eq_zero.mp z).symm
  have mid : (x.1,y.2) ∈ facePair K v S T := ⟨hx.1,hy.2.1,eq.trans hy.2.2⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  exact ne ((pair_eq gen ok hs ht hi hx mid rfl).trans
    (Prod.swap_injective (pair_eq gen ok.flip ht hs hj (flip_pair mid) (flip_pair hy) rfl)))

end
end WeakSakuma.Position
end
