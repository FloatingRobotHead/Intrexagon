module

public import Intrexagon.WeakVision

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Graph
open Set Filter Topology Placed Chord Support Level
noncomputable section

variable {J : Camera} {K : Knot} {p h e x q : ℝ} {H : Set Pt} {A B t y : Pt}
  {φ : Pt →L[ℝ] ℝ} {Y : Type} [MetricSpace Y] {ξ : Y → ℝ} {r : Y}

abbrev ThreeTimes := ℝ × ℝ × ℝ

structure OnBeam (K : Knot) (q : ℝ) (w : ThreeTimes) : Prop where
  middle : ∀ p, ray K p w.2.1 ∈ openSegment ℝ (ray K p w.1) (ray K p w.2.2)
  spine : ∀ p, ∃ a b : ℝ, ray K p q = a • ray K p w.1 + b • ray K p w.2.2

theorem same_beam (f : Faithful J) (a : front J K p h) (b : front J K p x)
    (m : proj J K p h = proj J K p x) :
    ray K p x = (alt J K p h / alt J K p x) • ray K p h := by
  have k : alt J K p h • ray K p h = alt J K p x • ray K p x := by
    apply sub_eq_zero.mp
    apply f
    · simp only [map_sub,map_smul,smul_eq_mul,alt,inv_mul_cancel₀ (ne_of_gt a),
        inv_mul_cancel₀ (ne_of_gt b),sub_self]
    · rw [map_sub,map_smul,map_smul]
      exact sub_eq_zero.mpr (congrArg Prod.fst m)
    · rw [map_sub,map_smul,map_smul]
      exact sub_eq_zero.mpr (congrArg Prod.snd m)
  rw [div_eq_inv_mul, mul_smul,k,inv_smul_smul₀ b.pos.ne']

theorem build_beam (f : Faithful J) (a : Bond J K q e h) (b : Bond J K q x e) :
    OnBeam K q (h,e,x) := by
  let u := alt J K q e / alt J K q h
  let v := alt J K q e / alt J K q x
  have small : u < 1 := (div_lt_one a.high.pos).mpr a.lt
  have large : 1 < v := (one_lt_div b.low.pos).mpr b.lt
  have nz := sub_ne_zero.mpr (small.trans large).ne'
  have l : ray K q h = u • ray K q e := same_beam f a.low a.high a.same
  have k : ray K q x = v • ray K q e := same_beam f b.high b.low b.same.symm
  have eq (p i : ℝ) : ray K p i = ray K q i + ray K p q := by unfold ray; abel
  have rep (p i j : ℝ) (w : i+j=1) :
      i • ray K p h + j • ray K p x = (i*u + j*v) • ray K q e + ray K p q := by
    rw [eq p h,eq p x,l,k,smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,
      ← add_smul,← add_smul,w,one_smul]
  constructor
  · intro p
    let i := (v-1)/(v-u)
    let j := (1-u)/(v-u)
    have sum : i+j = 1 := by unfold i j; field_simp; ring
    have c : i*u+j*v = 1 := by unfold i j; field_simp; ring
    have pos := sub_pos.mpr (small.trans large)
    refine ⟨i,j,div_pos (sub_pos.mpr large) pos,div_pos (sub_pos.mpr small) pos,sum,?_⟩
    change i • ray K p h + j • ray K p x = ray K p e
    rw [rep p i j sum,c,one_smul,← eq]
  intro p
  let i := v/(v-u)
  let j := -u/(v-u)
  have sum : i+j = 1 := by unfold i j; field_simp; ring
  have z : i*u+j*v = 0 := by unfold i j; field_simp; ring
  refine ⟨i,j,?_⟩
  change ray K p q = i • ray K p h + j • ray K p x
  rw [rep p i j sum,z,zero_smul,zero_add]

theorem OnBeam.between {w : ThreeTimes} (s : OnBeam K q w)
    (a : front J K p w.1) (b : front J K p w.2.2) (d : front J K p w.2.1) :
    proj J K p w.2.1 ∈ openSegment ℝ (proj J K p w.1) (proj J K p w.2.2) := by
  obtain ⟨i,j,pi,pj,_,rep⟩ := s.middle p
  let u := i * J.L (ray K p w.1) * alt J K p w.2.1
  let v := j * J.L (ray K p w.2.2) * alt J K p w.2.1
  have sum : u+v = 1 := by
    unfold u v
    rw [← add_mul,← smul_eq_mul i,← map_smul,← smul_eq_mul j,← map_smul,← map_add,rep,
      alt,mul_inv_cancel₀ (ne_of_gt d)]
  have ua : u * alt J K p w.1 = i * alt J K p w.2.1 := by
    unfold u alt
    field_simp [ne_of_gt a]
  have vb : v * alt J K p w.2.2 = j * alt J K p w.2.1 := by
    unfold v alt
    field_simp [ne_of_gt b]
  refine ⟨u,v,mul_pos (mul_pos pi a) d.pos,mul_pos (mul_pos pj b) d.pos,sum,?_⟩
  apply Prod.ext <;> simp only [proj,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,← mul_assoc,ua,vb,← rep,map_add,map_smul] <;> ring

theorem OnBeam.distinct {w : ThreeTimes} (s : OnBeam K q w) (f : Faithful J)
    (a : front J K p w.1) (b : front J K p w.2.2) (ord : (proj J K p w.1).2 ≠ 0)
    (flat : J.Y (ray K p q) = 0) (ne : K.curve q ≠ K.curve p) :
    proj J K p w.1 ≠ proj J K p w.2.2 := by
  intro eq
  obtain ⟨i,j,r⟩ := s.spine p
  rw [same_beam f a b eq,smul_smul,← add_smul] at r
  have nz : J.Y (ray K p w.1) ≠ 0 := fun n => ord (by simp [proj,n])
  rw [r,map_smul,smul_eq_mul] at flat
  rw [(mul_eq_zero.mp flat).resolve_right nz,zero_smul] at r
  exact ne (sub_eq_zero.mp r)

end
end Tame.Graph

end
