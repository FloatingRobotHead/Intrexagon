module

public import Intrexagon.RingChange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z : Plane} {a b c k l : ℝ} {F G : Plane ≃ₜ Plane}

structure Act (F : Plane ≃ₜ Plane) : Prop where
  pl : Form univ F
  off : EqOn F id innerᶜ

theorem Act.comp (h : Act G) (q : Act F) : Act (F.trans G) :=
  ⟨h.pl.comp q.pl (mapsTo_univ _ _),fun _ u => (congrArg G (q.off u)).trans (h.off u)⟩

theorem Act.symm (h : Act F) : Act F.symm := by
  have i := Poly.inverse h.pl F.continuous.continuousOn F.injective.injOn (by simp)
  have k := inverse_map (k := F.symm) i (fun _ _ => F.symm_apply_apply _)
  rw [image_univ,F.surjective.range_eq] at k
  exact ⟨k,fun z n => F.symm_apply_eq.mpr (h.off n).symm⟩

theorem Act.preserve (h : Act F) (m : x ∈ Poly.inner) : F x ∈ Poly.inner := by
  by_contra n
  have e : F x = x := F.injective (h.off n)
  exact n (e.symm ▸ m)

theorem Act.rim (h : Act F) : EqOn F id Poly.edge :=
  fun _ q => h.off (fun m => (inner_iff.mp m).ne (edge_iff.mp q))

theorem Act.slab (h : Act F) : MapsTo F WeakSakuma.slab WeakSakuma.slab := by
  intro x q
  rcases slab_cases q with e|e
  · exact inner_slab (h.preserve e)
  rw [h.rim e]; exact q

theorem Act.fit (h : Act F) : Fit F WeakSakuma.slab WeakSakuma.slab :=
  ⟨F.continuous.continuousOn,h.slab,F.injective.injOn,
    fun x m => ⟨_,h.symm.slab m,F.apply_symm_apply x⟩⟩

abbrev turn := Homeomorph.prodComm ℝ ℝ
theorem turn_pl : Form univ turn := (Writes.ident _ _).snd.prod (Writes.ident _ _).fst

theorem Act.other (h : Act F) : Act ((turn.trans F).trans turn) := by
  refine ⟨turn_pl.comp (h.pl.comp turn_pl (mapsTo_univ _ _)) (mapsTo_univ _ _),?_⟩
  intro z n
  have i : turn z ∉ Poly.inner := by
    change z.swap ∉ Poly.inner
    simpa only [mem_compl_iff,inner_iff,Prod.norm_def,Prod.fst_swap,Prod.snd_swap,max_comm] using n
  change turn (F (turn z)) = z
  rw [h.off i]
  rfl

def room (k l : ℝ) (x : Plane) :=
  max 0 (min (k*(1-|x.1|)) (l*(1-|x.2|)))

theorem room_nn (k l : ℝ) (x : Plane) : 0 ≤ room k l x := le_max_left _ _
theorem room_cont (k l : ℝ) : Continuous (room k l) := by unfold room; fun_prop
theorem room_form (k l : ℝ) : Form univ (room k l) :=
  (Writes.const _ _ _).mx ((((Writes.const _ _ _).sub (Writes.ident _ _).fst.abs).mul k).mn
    (((Writes.const _ _ _).sub (Writes.ident _ _).snd.abs).mul l))

theorem room_out (h : 0 ≤ k) (u : 0 ≤ l) (n : x ∉ Poly.inner) : room k l x = 0 := by
  rw [inner_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,not_lt,le_max_iff] at n
  refine max_eq_left (le_trans ?_ le_rfl)
  rcases n with t|t
  · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr t))
  exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos u (sub_nonpos.mpr t))

theorem room_lip (h : 0 ≤ k) (m : k < 1) (e : x.2 = y.2) (t : x.1 < y.1) :
    |room k l x - room k l y| < y.1 - x.1 := by
  have j := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y.1 x.1) h
  rw [abs_of_pos (sub_pos.mpr t)] at j
  have w := j.trans_lt (mul_lt_of_lt_one_left (sub_pos.mpr t) m)
  have b : |k*(1-|x.1|) - k*(1-|y.1|)| < y.1-x.1 := by
    rwa [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg h]
  unfold room
  rw [e, max_comm 0,max_comm 0]
  refine lt_of_le_of_lt (abs_max_sub_max_le_abs _ _ _) ?_
  exact (abs_min_sub_min_le_max _ _ _ _).trans_lt
    (max_lt b (by rw [sub_self,abs_zero]; exact sub_pos.mpr t))

end
end Tame.Square

end
