module

public import Intrexagon.HorizontalLip

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn PL Function
noncomputable section

structure Separate (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip) : Prop where
  dis : Pairwise (Disjoint on S)
  out : ∀ n x, x ∉ S n → F n x = x
  tail : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x, dist (F n x) x < ε

variable {S : ℕ → Set Strip} {F : ℕ → Strip ≃ₜ Strip}
  {i n : ℕ} {x : Strip}

theorem region_preserved {U : Set Strip} {H : Strip ≃ₜ Strip}
    (h : ∀ x, x ∉ U → H x = x) (m : x ∈ U) : H x ∈ U := by
  by_contra n
  apply n
  rwa [H.injective (h _ n)]

namespace Separate

theorem stays (a : Separate S F) (m : x ∈ S i) : F i x ∈ S i :=
  region_preserved (a.out i) m

theorem inv (a : Separate S F) : Separate S (fun i => (F i).symm) := by
  refine ⟨a.dis,fun i x n => (F i).symm_apply_eq.mpr (a.out _ _ n).symm,?_⟩
  intro ε pos
  filter_upwards [a.tail _ pos] with i hi x
  simpa only [Homeomorph.apply_symm_apply,dist_comm] using hi ((F i).symm x)

open Classical in
def unionMap (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip) (x : Strip) :=
  if h : ∃ i, x ∈ S i then F h.choose x else x

theorem on_part (a : Separate S F) (m : x ∈ S i) : unionMap S F x = F i x := by
  unfold unionMap
  split
  · rename_i h
    have e : h.choose = i := by_contra fun ne => disjoint_left.mp (a.dis ne) h.choose_spec m
    rw [e]
  · rename_i h; exact (h ⟨i,m⟩).elim

theorem off_parts (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip)
    (m : ¬ ∃ i, x ∈ S i) : unionMap S F x = x := by simp [unionMap,m]

theorem undo (a : Separate S F) :
    LeftInverse (unionMap S (fun i => (F i).symm)) (unionMap S F) := by
  intro x
  by_cases h : ∃ i, x ∈ S i
  · obtain ⟨i,m⟩ := h
    rw [a.on_part m,a.inv.on_part (a.stays m),(F i).symm_apply_apply]
  rw [off_parts S F h,off_parts _ _ h]

def Partial (S : ℕ → Set Strip) (F : ℕ → Strip ≃ₜ Strip) (n : ℕ) (G : Strip ≃ₜ Strip) :=
  (∀ i < n, ∀ x ∈ S i, G x = F i x) ∧ (∀ x, (∀ i < n, x ∉ S i) → G x = x)

theorem partial_inv {G : Strip ≃ₜ Strip} (a : Separate S F) (g : Partial S F n G) :
    Partial S (fun i => (F i).symm) n G.symm := by
  refine ⟨?_,fun x h => G.symm_apply_eq.mpr (g.2 x h).symm⟩
  intro i hi x hx
  apply G.symm_apply_eq.mpr
  rw [g.1 i hi _ (a.inv.stays hx),(F i).apply_symm_apply]

theorem finite (a : Separate S F) (ap : ∀ i, Made (F i)) (n : ℕ) :
    ∃ G, Made G ∧ Partial S F n G := by
  induction n with
  | zero =>
    exact ⟨Homeomorph.refl _,(PL.linear (ContinuousLinearEquiv.refl ℝ Strip)).made,
      fun i hi => (Nat.not_lt_zero i hi).elim,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨G,g,p⟩ := ih
    refine ⟨G.trans (F n),g.trans (ap n),?_,?_⟩
    · intro i hi x hx
      rw [Homeomorph.trans_apply]
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
      · rw [p.2 x (fun j jn m => disjoint_left.mp (a.dis jn.ne) m hx)]
      rw [p.1 i lt _ hx]
      exact a.out _ _ (disjoint_left.mp (a.dis lt.ne) (a.stays hx))
    intro x m
    rw [Homeomorph.trans_apply,p.2 x (fun i hi => m i (Nat.lt_succ_of_lt hi)),a.out _ _ (m n (by omega))]

theorem uniform (a : Separate S F) (G : ℕ → Strip ≃ₜ Strip)
    (p : ∀ n, Partial S F n (G n)) :
    TendstoUniformly (fun n => (G n : Strip → Strip)) (unionMap S F) atTop := by
  apply tendstoUniformly_iff.mpr
  intro ε pos
  obtain ⟨N,b⟩ := eventually_atTop.mp (a.tail ε pos)
  filter_upwards [eventually_ge_atTop N] with n hn x
  by_cases k : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := k
    rw [a.on_part hi]
    rcases lt_or_ge i n with l|l
    · rw [(p n).1 _ l x hi,dist_self]
      exact pos
    have no : ∀ j < n, x ∉ S j :=
      fun j jn hj => disjoint_left.mp (a.dis (jn.trans_le l).ne) hj hi
    rw [(p n).2 x no]
    exact b i (hn.trans l) x
  rw [off_parts S F k,(p n).2 x (fun i _ hi => k ⟨i,hi⟩),dist_self]
  exact pos

theorem assemble (a : Separate S F) (ap : ∀ i, Made (F i)) :
    ∃ H : Strip ≃ₜ Strip, Made H ∧ (∀ i, ∀ x ∈ S i, H x = F i x) ∧
      ∀ x, (∀ i, x ∉ S i) → H x = x := by
  choose G g p using a.finite ap
  have t := a.uniform G p
  have u := a.inv.uniform (fun n => (G n).symm) (fun n => a.partial_inv (p n))
  let H : Strip ≃ₜ Strip :=
    ⟨⟨unionMap S F,unionMap S (fun n => (F n).symm),a.undo,a.inv.undo⟩,
    t.continuous (Frequently.of_forall fun i => (G i).continuous),
    u.continuous (Frequently.of_forall fun i => (G i).symm.continuous)⟩
  have settled : Settles G H := by
    intro D o b
    by_cases q : ∃ i, ∃ x ∈ D, F i x ≠ x
    · obtain ⟨i,x,d,v⟩ := q
      refine ⟨D ∩ {z | F i z ≠ z},inter_subset_left,o.inter
        (isOpen_ne_fun (F i).continuous continuous_id),⟨x,d,v⟩,?_⟩
      filter_upwards [eventually_gt_atTop i] with n hn z hz
      have m : z ∈ S i := by_contra fun t => hz.2 (a.out i z t)
      exact ((p n).1 i hn z m).trans (a.on_part m).symm
    push Not at q
    refine ⟨D,Subset.rfl,o,b,Eventually.of_forall fun n z hz => ?_⟩
    by_cases k : ∃ i, z ∈ S i
    · obtain ⟨i,hi⟩ := k
      change G n z = unionMap S F z
      rw [a.on_part hi]
      by_cases l : i < n
      · exact (p n).1 i l z hi
      exact ((p n).2 z (fun j e d =>
        disjoint_left.mp (a.dis (e.trans_le (le_of_not_gt l)).ne) d hi)).trans (q i z hz).symm
    exact ((p n).2 z (fun _ _ e => k ⟨_,e⟩)).trans (off_parts S F k).symm
  have hy : Made H := Made.uniform g settled t u
  exact ⟨H,hy,fun _ _ m => a.on_part m,fun _ m => off_parts S F (not_exists.mpr m)⟩

end Separate
end
end Tame.Flow

end
