module

public import Intrexagon.OpenLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear

variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {m : Mode} {u v : Z}
variable {s : Bool} {h : ℝ → ℝ}
variable {T S : Set ℝ}
variable {U : Set ℝ} {duty : ℝ → Option Bool}

def Seen (h : ℝ → ℝ) (s : Bool) (l r : ℝ) :=
  ∃ x ∈ Ioo l r, 0 < orients s h x

structure LateGuide (J : Camera) (K : Knot) (p k L l t r : ℝ)
    (d : ℝ → Option Bool) : Prop where
  off : ∀ i ∉ Ioo t r, d i = none
  good : ∀ i ∈ Ioo t r, ordinate J K p i = k →
    ∃ s, (∀ᶠ x in 𝓝 i, d x = some s) ∧ Seen (level J K p k) s l r ∧
      ∀ j ∈ Icc L l, Bond J K p j i → ¬ Access J K p k s j i

theorem LateGuide.middle (d : LateGuide J K p k L l t r duty) (lt : l < t)
    (mj : j ∈ wings L l r R) : duty j = none :=
  d.off _ (fun z => mj.elim (fun h => h.2.not_ge (lt.trans z.1).le) (fun h => z.2.not_gt h.1))

theorem LateGuide.early (d : LateGuide J K p k L l t r duty) (it : i < t) :
    ∀ᶠ x in 𝓝 i, duty x = none := by
  filter_upwards [Iio_mem_nhds it] with x h using d.off x (fun a => h.not_gt a.1)

theorem EarlyGuide.seen (u : EarlyGuide J K p k L l t r R s) : Seen (level J K p k) s l r := by
  obtain ⟨x,m,_⟩ := u.start.1
  exact u.start.2 _ ⟨m.1.trans m.2,le_rfl⟩ u.start.1

variable (q : NearShort J K p m L a l t r R)
include q

theorem NearShort.late_guide (sg : Signed m k) :
    ∃ d, LateGuide J K p k L l t r d := by
  classical
  let S := {i ∈ Ioo t r | ordinate J K p i = k}
  let U := fun s => cleanLeft J K p k L l r s ∩ {i : ℝ | Seen (level J K p k) s l r}
  have op (s) : IsOpen (U s) := (cleanLeft_open _ _ _ _ _ _ _ _).inter isOpen_const
  have earlier (i) (mi : i ∈ S) : i ∈ Ioo l r := ⟨q.lt.trans mi.1.1,mi.1.2⟩
  have ready (T : Set ℝ) (b : T ⊆ S) (c : IsPreconnected T) : ∃ s, T ⊆ U s := by
    obtain ⟨s,h,z⟩ := q.late c sg (fun _ e => (b e).1) (fun _ e => (b e).2)
      (fun _ e => q.gap q.lt (b e).1.1)
    refine ⟨s,?_⟩
    intro i mi
    obtain ⟨x,mx,v⟩ := (z i mi).occurs
    exact ⟨(q.clean (earlier _ (b mi))).mpr (h _ mi),x,⟨mx.1,mx.2.trans (b mi).1.2⟩,v⟩
  obtain ⟨d,n,z⟩ := component_labels (S := S) op (isOpen_Ioo (a := t) (b := r)) (fun _ e => e.1) ready
  refine ⟨d,n,?_⟩
  intro i mi y
  obtain ⟨s,⟨a,b⟩,u⟩ := z i ⟨mi,y⟩
  exact ⟨s,u,b,(q.clean (earlier i ⟨mi,y⟩)).mp a⟩

end
end Tame.Level

end
