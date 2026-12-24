module

public import Tame.Statement
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame
open Set
theorem polygon_range_rotate (w : Fin 6 → Space) (k : Fin 6) :
    range (polygonMap (fun i => w (i+k))) = range (polygonMap w) := by
  have sub (v : Fin 6 → Space) (j : Fin 6) :
      range (polygonMap (fun i => v (i+j))) ⊆ range (polygonMap v) := by
    rintro _ ⟨⟨i,s⟩,rfl⟩
    exact ⟨(i+j,s),by simp [polygonMap,add_right_comm]⟩
  exact Subset.antisymm (sub w k) (by simpa using sub (fun i => w (i+k)) (-k))

theorem normalize_turn (K : Knot) (t : Fin 6 → ℝ)
    (asc : StrictMono t) (span : t 5 < t 0+1) :
    ∃ (u : Fin 6 → ℝ) (k : Fin 6), StrictMono u ∧ (∀ i, u i ∈ Ico 0 1) ∧
      K.curve ∘ u = fun i => (K.curve ∘ t) (i+k) := by
  classical
  let n : ℤ := ⌊t 0⌋
  have low (i : Fin 6) : (n:ℝ) ≤ t i :=
    (Int.floor_le (t 0)).trans (asc.monotone (Fin.zero_le i))
  have hi₀ : t 0<(n:ℝ)+1 := Int.lt_floor_add_one _
  have width (i j : Fin 6) : t i<t j+1 :=
    (asc.monotone (show i≤5 by omega)).trans_lt (span.trans_le
      (add_le_add_left (asc.monotone (Fin.zero_le j)) 1))
  have hi (i : Fin 6) : t i<(n:ℝ)+2 := by linarith [width i 0]
  have per (s : ℝ) (j : ℤ) : K.curve (s-j)=K.curve s := by
    simpa only [mul_one] using K.periodic.sub_int_mul_eq (x:=s) j
  let high := Finset.univ.filter (fun i => (n:ℝ)+1 ≤ t i)
  by_cases present : high.Nonempty
  · let k := high.min' present
    have hk : (n:ℝ)+1≤t k := (Finset.mem_filter.mp (high.min'_mem present)).2
    have below {j : Fin 6} (e : j<k) : t j<(n:ℝ)+1 := by
      by_contra! bad
      exact (not_le_of_gt e) (high.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩))
    let u (i : Fin 6) := if i.val+k.val < 6 then t (i+k)-(n:ℝ)-1 else t (i+k)-(n:ℝ)
    have index (i : Fin 6) : (i+k).val=(i.val+k.val)%6 := Fin.val_add _ _
    have sorted : StrictMono u := by
      intro i j lt
      have ij : i.val<j.val := lt
      by_cases wi : i.val+k.val<6 <;> by_cases wj : j.val+k.val<6
      · simp only [u,wi,wj,ite_true]; linarith [asc (show i+k<j+k from
          (show (i+k).val<(j+k).val by rw [index,index]; omega))]
      · simp only [u,wi,wj,ite_true,ite_false]; linarith [width (i+k) (j+k)]
      · omega
      · simp only [u,wi,wj,ite_false]; linarith [asc (show i+k<j+k from
          (show (i+k).val<(j+k).val by rw [index,index]; omega))]
    have bounds (i) : u i∈Ico (0:ℝ) 1 := by
      by_cases wrap : i.val+k.val<6
      · simp only [u,wrap,ite_true]
        have after := hk.trans (asc.monotone (show k ≤ (i+k) from
          (show k.val ≤ (i+k).val by rw [index]; omega)))
        constructor <;> linarith [hi (i+k)]
      · simp only [u,wrap,ite_false]
        have before := below (show i+k<k from (show (i+k).val<k.val by rw [index]; omega))
        constructor <;> linarith [low (i+k)]
    have vertices : K.curve ∘ u=fun i => (K.curve ∘ t) (i+k) := by
      funext i
      change K.curve (u i)=K.curve (t (i+k))
      by_cases w : i.val+k.val<6
      · simp only [u,w,ite_true]
        rw [show t (i+k)-(n:ℝ)-1=t (i+k)-((n+1:ℤ):ℝ) by push_cast; ring]
        exact per _ _
      · simp only [u,w,ite_false]; exact per _ _
    exact ⟨u,k,sorted,bounds,vertices⟩
  · let u (i : Fin 6) := t i-(n:ℝ)
    have vertices : K.curve ∘ u=K.curve ∘ t := funext (fun i => per _ n)
    refine ⟨u,0,fun i j e => sub_lt_sub_right (asc e) _,fun i => ?_,by rw [vertices]; simp only [add_zero]⟩
    have below : t i<(n:ℝ)+1 := by
      apply lt_of_not_ge
      intro ge
      exact present ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ge⟩⟩
    exact ⟨sub_nonneg.mpr (low i),by dsimp [u]; linarith⟩

end Tame

end
