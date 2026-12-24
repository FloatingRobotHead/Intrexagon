module

public import PositiveBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.Common
open Set Filter Topology Split
noncomputable section
variable {K : Knot} {P I : Set Space} {t : Fin 6 → ℝ} {L : Set (Set Space)}
    {A : ScaleArray K L} {m n k : ℕ}

def Band (K : Knot) (I : Set Space) (t : Fin 6 → ℝ) (rev : Bool) : Prop :=
  if rev then ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I
  else ∀ s ∈ Icc (t 3) (t 1 + 1), K.curve s ∈ I

private theorem flat (hp : IsClosed P) (hi : SectionInterval K P I)
    {a b x : ℝ} (arc : ∀ s ∈ Icc a b, K.curve s ∈ I) (l : a < x) (r : x < b) :
    K.curve x ∉ K.activeImage P := by
  rw [K.curve_mem_activeImage_iff,K.activeTimes_eq hp]
  intro h
  apply h.2
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [lt_mem_nhds l,gt_mem_nhds r] with s ls sr
  exact hi.on_plane (arc s ⟨ls.le,sr.le⟩)

theorem labels (hp : IsClosed P) (hi : SectionInterval K P I) (ord : StrictMono t)
    (len : t 5 < t 0 + 1) {rev : Bool} (band : Band K I t rev) {i : Fin 6}
    (act : K.curve (t (modelToCyclic i)) ∈ K.activeImage P) :
    if rev then i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3 else i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5 := by
  cases rev
  · change ∀ s ∈ Icc (t 3) (t 1 + 1), K.curve s ∈ I at band
    have au := ord (by decide : (0 : Fin 6) < 1)
    have zd := ord (by decide : (4 : Fin 6) < 5)
    have wz := ord (by decide : (3 : Fin 6) < 4)
    have right := add_lt_add_left au 1
    have z := flat hp hi band wz (zd.trans (len.trans right))
    have d := flat hp hi band (wz.trans zd) (len.trans right)
    have a := flat hp hi band (wz.trans (zd.trans len)) right
    rw [K.periodic] at a
    exact ⟨by rintro rfl; exact z act, by rintro rfl; exact a act, by rintro rfl; exact d act⟩
  · change ∀ s ∈ Icc (t 0) (t 4), K.curve s ∈ I at band
    have middle (j) (l : (0 : Fin 6) < modelToCyclic j) (r : modelToCyclic j < 4) : i ≠ j := by
      rintro rfl
      exact flat hp hi band (ord l) (ord r) act
    exact ⟨middle 0 (by decide) (by decide), middle 1 (by decide) (by decide),
      middle 3 (by decide) (by decide)⟩

end
end Tame.Ray.Box.Common

end
