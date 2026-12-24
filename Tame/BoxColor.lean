module

public import Tame.RayEnd
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UrysohnsLemma

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set
noncomputable section

abbrev Face (ι : Type) := Time × (ι → Time)
abbrev Sq (ι : Type) := Time × Face ι
abbrev Strip (ι : Type) := ℝ × Face ι

variable {ι : Type}

def shift (n : ℤ) (p : Strip ι) : Strip ι := (p.1+n,p.2)

@[simp] theorem shift_zero (p : Strip ι) : shift 0 p = p := by simp [shift]

theorem shift_add (i j : ℤ) (p : Strip ι) : shift i (shift j p) = shift (j+i) p := by
  simp [shift,add_assoc]

def Seam (A : Set (Sq ι)) : Prop := ∀ y, (0,y) ∈ A ↔ (1,y) ∈ A

theorem Seam.wrap_mem {A : Set (Sq ι)} (sa : Seam A) (x : Time) (y : Face ι) :
    (wrap x.val,y) ∈ A ↔ (x,y) ∈ A := by
  rcases x.property.2.eq_or_lt with eq|lt
  · have e : x = 1 := Subtype.ext eq
    subst x
    rw [show wrap (1 : Time).val = 0 from Subtype.ext Int.fract_one]
    exact sa y
  · rw [show wrap x.val = x from Subtype.ext (Int.fract_eq_self.mpr ⟨x.property.1,lt⟩)]

theorem coloring {A B : Set (Sq ι)}
    (ha : IsClosed A) (hb : IsClosed B) (sa : Seam A) (sb : Seam B)
    (dis : Disjoint A B) :
    ∃ g : Sq ι → ℝ, Continuous g ∧ (∀ y, g (0,y) = g (1,y)) ∧
      (∀ p ∈ A, g p < 0) ∧ (∀ p ∈ B, 0 < g p) := by
  let q (p : Sq ι) := ((p.1.val : AddCircle (1:ℝ)),p.2)
  have cq : Continuous q :=
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst.subtype_val).prodMk continuous_snd
  have sep : Disjoint (q '' A) (q '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨x,u⟩,hx,e⟩ ⟨⟨y,v⟩,hy,rfl⟩
    obtain ⟨eq,rfl⟩ := Prod.mk.inj e
    have mem (t : ℝ) : Int.fract t ∈ Ico 0 (0+1) := by
      rw [zero_add]
      exact ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
    have same : wrap x.val = wrap y.val := Subtype.ext
      ((AddCircle.injOn_coe_Ico (1:ℝ) 0) (mem _) (mem _)
        ((AddCircle.coe_fract _).trans (eq.trans (AddCircle.coe_fract _).symm)))
    have h := (sa.wrap_mem x _).mpr hx
    rw [same] at h
    exact Set.disjoint_left.mp dis h ((sb.wrap_mem y _).mpr hy)
  obtain ⟨F,hA,hB,_⟩ := exists_continuous_zero_one_of_isClosed
    (ha.isCompact.image cq).isClosed (hb.isCompact.image cq).isClosed sep
  refine ⟨fun p => F (q p) - 1/2,(F.continuous.comp cq).sub continuous_const,?_,?_,?_⟩
  · intro y
    simp [q,AddCircle.coe_period (1:ℝ)]
  · intro p hp
    norm_num [hA (mem_image_of_mem q hp)]
  · intro p hp
    norm_num [hB (mem_image_of_mem q hp)]

def lift (p : Sq ι) : Strip ι := (p.1.val,p.2)

theorem up {A B : Set (Sq ι)} (sa : Seam A) (sb : Seam B)
    (p : Sq ι) (hp : p ∉ A ∪ B) :
    lift p ∈ {q : Strip ι | (wrap q.1,q.2) ∉ A ∪ B} := by
  change (wrap p.1.val,p.2) ∉ A ∪ B
  exact fun h => hp (h.imp (sa.wrap_mem _ _).mp (sb.wrap_mem _ _).mp)

end
end Tame.Ray.Box

end
