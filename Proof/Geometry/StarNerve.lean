module

public import StarTower

@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower Terminal
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

def enlarged (r : Projection L.stage B) (i : Fin n) : Set B.X :=
  {p | 0 < (r.q p).val (L.v i) ∧ ∀ j, p ∈ L.piece B j → (L.piece B i ∩ L.piece B j).Nonempty}

theorem projected (r : Projection L.stage B) {p : B.X} {i : Fin n}
    (hp : p ∈ L.piece B i) : r.q p ∈ L.patch i := by
  rw [← L.piece_target r i]
  exact ⟨p,hp,rfl⟩

theorem piece_sub (r : Projection L.stage B) (i : Fin n) : L.piece B i ⊆ L.enlarged r i :=
  fun p hp => ⟨L.pos.trans_le (L.projected r hp),fun _ h => ⟨p,hp,h⟩⟩

theorem mem_piece_of_meet (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (h : (L.piece B i ∩ L.piece B j).Nonempty)
    {p : B.X} (hp : p ∈ L.piece B j) (hpi : r.q p ∈ L.patch i) : p ∈ L.piece B i := by
  rw [← L.piece_target r i] at hpi
  obtain ⟨q,hq,hqp⟩ := hpi
  exact (L.coincide_of_meet tr r h hq hp hqp) ▸ hq

theorem bw_center (small : a < 1/4)
    (dim : ∀ x ∈ K.points, ({v | x v ≠ 0} : Set V).ncard ≤ 4) (x : ↥K.points) :
    ∃ y : ↥K.points, (∀ v, x.val v = 0 → y.val v = 0) ∧
      ∀ v, 0 < x.val v → a < y.val v := by
  classical
  let S := Finset.univ.filter fun v => x.val v ≠ 0
  have eq : (↑S : Set V) = {v | x.val v ≠ 0} := by ext; simp [S]
  have count : S.card ≤ 4 := by
    rw [← Set.ncard_coe_finset,eq]
    exact dim _ x.property
  have ne : S.Nonempty := by
    by_contra h
    have hz (v) : x.val v = 0 := by
      by_contra hv
      exact h ⟨v,by simp [S,hv]⟩
    have total := K.total _ x.property
    simp [hz] at total
  have pos : (0:ℝ) < S.card := by exact_mod_cast ne.card_pos
  let y := fun v => if v ∈ S then (1 / S.card : ℝ) else 0
  have sub (v) (h : x.val v = 0) : y v = 0 := by simp [y,S,h]
  have mem : y ∈ K.points := by
    apply K.face _ x.property y _ _ sub
    · intro v
      unfold y
      split <;> positivity
    simp only [y,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
    exact mul_one_div_cancel pos.ne'
  refine ⟨⟨y,mem⟩,sub,fun v hv => ?_⟩
  change a < y v
  rw [show y v = (1/S.card:ℝ) by simp [y,S,hv.ne']]
  exact small.trans_le (one_div_le_one_div_of_le pos (by exact_mod_cast count))

variable {L}

end
end WeakSakuma.StarGraph
end
