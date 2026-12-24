module

public import Intrexagon.SquareBand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Square
open Set Function Topology Metric Filter WeakSakuma Poly
noncomputable section
variable {x y z p : Plane} {a b c r k l : ℝ}
open Tame.Cut
variable {S U : Set R3} {d e v : Plane → R3}

def half (x : Plane) := (1/2:ℝ) • x
theorem half_norm (x : Plane) : ‖half x‖ = ‖x‖/2 := by
  rw [half,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

theorem half_in (m : x ∈ slab) : half x ∈ Hole.core := by
  change ‖half x‖ ≤ 1/2
  rw [half_norm]
  exact div_le_div_of_nonneg_right m (by norm_num)

theorem core_in : Hole.core ⊆ Poly.inner := fun _ m => inner_iff.mpr
  (lt_of_le_of_lt m (by norm_num : (1:ℝ)/2 < 1))

theorem half_in' (m : x ∈ slab) : half x ∈ slab := inner_slab (core_in (half_in m))

theorem double_half (x : Plane) : (2:ℝ) • half x = x := by
  rw [half,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]

def level (r : ℝ) (x : Plane) := 1 - r*(2*‖x‖-1)
def roll (r : ℝ) (x : Plane) := radial (level r x) (annDir x)
def enlarge (r : ℝ) (d e : Plane → R3) (x : Plane) :=
  if ‖x‖ ≤ 1/2 then d ((2:ℝ) • x) else e (roll r x)

theorem roll_cont (r) : Continuous (roll r) :=
  radial_cont (by unfold level; fun_prop) annDir_cont

theorem roll_form (r) : Form univ (roll r) := by
  have m := Writes.ident (univ : Set Plane) id
  exact radial_form ((Writes.const univ id (1:ℝ)).sub
    (((m.norm2.mul 2).sub (Writes.const univ id (1:ℝ))).mul r)) (dir_form m)

theorem roll_spec (i : 0 < r) (j : r ≤ 1/2) (m : x ∈ Hole.band) :
    ‖roll r x‖ = level r x ∧ annDir (roll r x) = annDir x := by
  apply radial_spec _ _ (Hole.dir_edge m)
  · unfold level
    nlinarith [m.1,m.2]
  unfold level
  nlinarith [m.1]

theorem roll_slab (i : 0 < r) (j : r ≤ 1/2) : MapsTo (roll r) Hole.band slab := by
  intro z m
  change ‖roll r z‖ ≤ 1
  rw [(roll_spec i j m).1,level]
  nlinarith [m.1]

theorem roll_strip (i : 0 < r) (j : r ≤ 1/2) (m : x ∈ slab) (n : 1/2 < ‖x‖) :
    roll r x ∈ strip (1-2*r) := by
  unfold strip
  rw [mem_ofPred_eq,(roll_spec i j ⟨n.le,m⟩).1,level]
  have t : ‖x‖ ≤ 1 := m
  constructor <;> nlinarith

theorem roll_inj (i : 0 < r) (j : r ≤ 1/2) : InjOn (roll r) Hole.band := by
  intro x h y k e
  obtain ⟨b,c⟩ := roll_spec i j h
  obtain ⟨l,m⟩ := roll_spec i j k
  rw [e,l] at b
  rw [e,m] at c
  unfold level at b
  apply annDir_inj _ c.symm
  linarith [mul_left_cancel₀ i.ne' (sub_right_inj.mp b)]

theorem enlarge_first (r) (d e) : EqOn (enlarge r d e) (fun x => d ((2:ℝ) • x)) Hole.core :=
  fun _ h => ite_eq_left h

theorem enlarge_rest (q : Pair d e) (r : ℝ) : EqOn (enlarge r d e) (e ∘ roll r) Hole.band := by
  intro z m
  rcases m.1.eq_or_lt with t|t
  · rw [enlarge_first _ _ _ t.ge,comp_apply,roll,
      show level r z = 1 by rw [level,← t]; ring,radial_one (Hole.dir_edge m),annDir_half t.symm]
    exact q.eq ((annDir_half t.symm) ▸ Hole.dir_edge m)
  exact ite_eq_right t.not_ge

theorem enlarge_disk (q : Pair d e) (i : 0 < r) (j : r ≤ 1/2) : Disk (enlarge r d e) := by
  have h : MapsTo (fun z : Plane => (2:ℝ) • z) Hole.core slab := fun _ m => Hole.core_double m
  have k := roll_slab i j
  refine ⟨?_,?_,?_⟩
  · rw [Hole.core_cover]
    exact ContinuousOn.union_of_isClosed
      ((q.a.cont.comp (continuous_const_smul _).continuousOn h).congr (enlarge_first _ _ _))
      ((q.b.cont.comp (roll_cont r).continuousOn k).congr (enlarge_rest q r))
      (isClosed_le continuous_norm continuous_const)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  · have ne {x y} (m : x ∈ Hole.core) (v : y ∈ slab) (p : 1/2 < ‖y‖) :
        enlarge r d e x ≠ enlarge r d e y := by
      rw [enlarge_first _ _ _ m,enlarge_rest q r ⟨p.le,v⟩,comp_apply]
      exact fun t => disjoint_left.mp q.symm.miss
        ⟨_,strip_inside _ (roll_strip i j v p),t.symm⟩ (mem_image_of_mem _ (h m))
    intro x m y n z
    rcases le_or_gt ‖x‖ (1/2) with a|a <;> rcases le_or_gt ‖y‖ (1/2) with b|b
    · rw [enlarge_first _ _ _ a,enlarge_first _ _ _ b] at z
      exact (smul_right_inj (by norm_num : (2:ℝ) ≠ 0)).mp (q.a.inj (h a) (h b) z)
    · exact (ne a n b z).elim
    · exact (ne b m a z.symm).elim
    rw [enlarge_rest q r ⟨a.le,m⟩,enlarge_rest q r ⟨b.le,n⟩] at z
    exact roll_inj i j ⟨a.le,m⟩ ⟨b.le,n⟩ (q.b.inj (k ⟨a.le,m⟩) (k ⟨b.le,n⟩) z)
  rw [Hole.core_cover]
  exact (q.a.pl.comp ((Writes.ident _ id).smul (2:ℝ)) h).congr (enlarge_first _ _ _).symm |>.join
    ((q.b.pl.comp ((roll_form r).mono (subset_univ _)) k).congr (enlarge_rest q r).symm)

theorem widen (q : Divide S d e) (c : IsClosed U) (s : U ⊆ face e) :
    ∃ v, Disk v ∧ panel v ⊆ S ∧ Disjoint (panel v) U ∧ ∀ x ∈ slab, v (half x) = d x := by
  obtain ⟨t,⟨a,b⟩,_,j⟩ := compact_core q.b c s
  let r := (1-t)/2
  have i : 0 < r := half_pos (sub_pos.mpr b)
  have l : r ≤ 1/2 := div_le_div_of_nonneg_right (sub_le_self _ a) (by norm_num)
  have h : panel (enlarge r d e) ⊆ panel d ∪ e '' strip t := by
    rintro _ ⟨x,m,rfl⟩
    rcases le_or_gt ‖x‖ (1/2) with n|n
    · rw [enlarge_first _ _ _ n]
      exact Or.inl (mem_image_of_mem _ (Hole.core_double n))
    rw [enlarge_rest q.toPair r ⟨n.le,m⟩]
    exact Or.inr ⟨_,(show 1-2*r = t by unfold r; ring) ▸ roll_strip i l m n,rfl⟩
  refine ⟨_,enlarge_disk q.toPair i l,h.trans (union_subset q.left
    ((image_mono (strip_slab _)).trans q.right)),
    (disjoint_union_left.mpr ⟨q.symm.miss.symm.mono_right s,j⟩).mono_left h,?_⟩
  intro x m
  rw [enlarge_first _ _ _ (half_in m)]
  exact congrArg d (double_half x)

end
end Tame.Square

end
