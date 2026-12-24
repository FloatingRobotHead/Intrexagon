module

public import Intrexagon.AfterLevels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ} {w : ℝ}
variable {T S : Set ℝ}
variable {U : Set ℝ} {duty : ℝ → Option Bool}

structure AtRight (J : Camera) (K : Knot) (p : ℝ) (m : Mode) (k L a l t r R : ℝ) : Prop
    extends NearShort J K p m L a l t r R where
  eq : ordinate J K p r = k
  dist : Distinguished J K p m k
  nq : Nonquiet J K p t k

def ReadyLate (J : Camera) (K : Knot) (p k L l : ℝ) (s : Bool) (i : ℝ) :=
  Seen (level J K p k) s l i ∧
    ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i

structure LateLabels (J : Camera) (K : Knot) (p k L l t r : ℝ)
    (d : ℝ → Option Bool) : Prop where
  off : ∀ i ∉ Ioo t r, d i = none
  marked : ∀ i ∈ Ioo t r, ordinate J K p i = k →
    ∃ s, (∀ᶠ x in 𝓝 i, d x = some s) ∧ ReadyLate J K p k L l s i

theorem Seen.widen (z : Seen h s i j) (a : l ≤ i) (b : j ≤ r) : Seen h s l r := by
  obtain ⟨x,m,q⟩ := z
  exact ⟨x,Ioo_subset_Ioo a b m,q⟩

theorem seen_open (h : ℝ → ℝ) (s l) : IsOpen {i | Seen h s l i} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro i ⟨x,⟨lx,xi⟩,z⟩
  filter_upwards [Ioi_mem_nhds xi] with j v using ⟨x,⟨lx,v⟩,z⟩

theorem LateLabels.get (v : LateLabels J K p k L l t r duty) (mi : i ∈ Ioo t r)
    (y : ordinate J K p i = k) (e : duty i = some s) :
    (∀ᶠ x in 𝓝 i, duty x = some s) ∧ ReadyLate J K p k L l s i := by
  obtain ⟨b,h,n⟩ := v.marked _ mi y
  obtain rfl := Option.some.inj (h.self_of_nhds.symm.trans e)
  exact ⟨h,n⟩

variable (q : AtRight J K p m k L a l t r R)
include q

theorem AtRight.labels : ∃ d, LateLabels J K p k L l t r d := by
  let S := {i ∈ Ioo t r | ordinate J K p i = k}
  let U := fun s => cleanLeft J K p k L l r s ∩ {i | Seen (level J K p k) s l i}
  have op (s) : IsOpen (U s) := (cleanLeft_open _ _ _ _ _ _ _ _).inter (seen_open _ _ _)
  have earlier (i) (mi : i ∈ S) : i ∈ Ioo l r := ⟨q.lt.trans mi.1.1,mi.1.2⟩
  have ready (T : Set ℝ) (b : T ⊆ S) (c : IsPreconnected T) : ∃ s, T ⊆ U s := by
    obtain ⟨s,h,z⟩ := q.late c q.dist.1 (fun _ e => (b e).1) (fun _ e => (b e).2)
      (fun _ e => q.gap q.lt (b e).1.1)
    exact ⟨s,fun i mi => ⟨(q.clean (earlier _ (b mi))).mpr (h _ mi),(z _ mi).occurs⟩⟩
  obtain ⟨d,n,z⟩ := component_labels (S := S) op isOpen_Ioo (fun _ e => e.1) ready
  refine ⟨d,n,?_⟩
  intro i mi y
  obtain ⟨s,⟨a,b⟩,u⟩ := z i ⟨mi,y⟩
  exact ⟨s,u,b,(q.clean (earlier i ⟨mi,y⟩)).mp a⟩

theorem AtRight.chosen : ∃ w, Chosen (layer J k) K p w :=
  q.dist.chosen q.sur.reg q.sur.levels.1
    ⟨(sub_lt_iff_lt_add.mpr q.tgt.pl).trans (q.frame.left.trans q.frame.gap),
      q.frame.right.trans q.tgt.rp⟩ q.active.bond.high q.eq

end
end Tame.Level

end
