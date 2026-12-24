module

public import Tame.Identified

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Lift
open Model
noncomputable section
namespace Chamber

private theorem ordered_rescale {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f)
    (hs : ∀ i, ∃ c : ℝ, 0 < c ∧ (g i).1 = c * (f i).1 ∧ (g i).2 = c * (f i).2)
    (t : Time) : Ordered (blend t f g) := by
  have scale (i) : ∃ c : ℝ, 0 < c ∧ (blend t f g i).1 = c * (f i).1 ∧
      (blend t f g i).2 = c * (f i).2 := by
    obtain ⟨a,ha,hax,hay⟩ := hs i
    refine ⟨_, mix_pos t one_pos ha, ?_, ?_⟩ <;> simp only [blend,mix,hax,hay] <;> ring
  intro i j hij
  obtain ⟨a,ha,hax,hay⟩ := scale i
  obtain ⟨b,hb,hbx,hby⟩ := scale j
  rw [hax, hby, hbx, hay]
  convert mul_pos (mul_pos ha hb) (hf i j hij) using 1
  ring

private theorem ordered_vertical {f g : Fin 6 → ℝ × ℝ} (hf : Ordered f) (hg : Ordered g)
    (hs : ∀ i, (g i).1 = (f i).1) (t : Time) : Ordered (blend t f g) := by
  have same (i) : (blend t f g i).1 = (f i).1 := by
    simp only [blend, mix, hs]
    ring
  intro i j hij
  rw [same, same]
  convert mix_pos t (hf i j hij) (hg i j hij) using 1
  simp only [blend, mix, hs]
  ring

private theorem positive {u z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) :
    (0 < u.1 ∧ 0 < z.1) ∧ (0 < u.2.1 ∧ 0 < z.2.1) ∧
    (0 < u.2.2.1 ∧ 0 < z.2.2.1) ∧ (0 < u.2.2.2 ∧ 0 < z.2.2.2) := by
  have pos (i : Fin 6) (hi : 0 < i) (hj : i < 5) :
      0 < (cols u z i).1 ∧ 0 < (cols u z i).2 := by
    have x := h i 5 hj
    have y := h 0 i hi
    rw [show cols u z 5 = (0,total z) by simp [cols],zero_mul,sub_zero] at x
    rw [show cols u z 0 = (total u,0) by simp [cols],mul_zero,sub_zero] at y
    exact ⟨pos_of_mul_pos_left x hz.le,pos_of_mul_pos_right y hu.le⟩
  exact ⟨pos 1 (by decide) (by decide),pos 2 (by decide) (by decide),
    pos 3 (by decide) (by decide),pos 4 (by decide) (by decide)⟩

private theorem adjust {u v z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) (a : 0 < v.1) (d : 0 < v.2.2.2)
    (l : v.1 ≤ u.1) (m : u.2.1 ≤ v.2.1) (n : u.2.2.1 ≤ v.2.2.1) (r : v.2.2.2 ≤ u.2.2.2) :
    ∃ w, 0 < total v ∧ 0 < total w ∧ ∀ t, Ordered (blend t (cols u z) (cols v w)) := by
  obtain ⟨i,j,k,s⟩ := positive hu hz h
  let w : Data := (v.1/u.1*z.1,v.2.1/u.2.1*z.2.1,v.2.2.1/u.2.2.1*z.2.2.1,v.2.2.2/u.2.2.2*z.2.2.2)
  have vp : 0 < total v :=
    hu.trans_le (sub_le_sub (add_le_add (add_le_add (neg_le_neg l) m) n) r)
  have wp : 0 < total w := hz.trans_le (sub_le_sub (add_le_add (add_le_add
    (neg_le_neg (mul_le_of_le_one_left i.2.le ((div_le_one i.1).mpr l)))
    (le_mul_of_one_le_left j.2.le ((one_le_div j.1).mpr m)))
    (le_mul_of_one_le_left k.2.le ((one_le_div k.1).mpr n)))
    (mul_le_of_le_one_left s.2.le ((div_le_one s.1).mpr r)))
  refine ⟨w,vp,wp,fun t => ordered_rescale h ?_ t⟩
  intro x
  fin_cases x
  · exact ⟨_,div_pos vp hu,(div_mul_cancel₀ _ hu.ne').symm,(mul_zero _).symm⟩
  · exact ⟨_,div_pos a i.1,(div_mul_cancel₀ _ i.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos (j.1.trans_le m) j.1,(div_mul_cancel₀ _ j.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos (k.1.trans_le n) k.1,(div_mul_cancel₀ _ k.1.ne').symm,rfl⟩
  · exact ⟨_,div_pos d s.1,(div_mul_cancel₀ _ s.1.ne').symm,rfl⟩
  exact ⟨_,div_pos wp hz,(mul_zero _).symm,(div_mul_cancel₀ _ hz.ne').symm⟩

private theorem final_order {f g : Fin 6 → ℝ × ℝ}
    (seg : ∀ t : Time, Ordered (blend t f g)) : Ordered g := by
  have e : blend 1 f g = g := by funext i; simp [blend, mix]
  exact e ▸ seg 1

theorem ordered_hex {u z : Data} (hu : 0 < total u) (hz : 0 < total z)
    (h : Ordered (cols u z)) : TrefoilHexagon (hex u z) := by
  obtain ⟨V,D⟩ := standard_totals
  let v : Data := (min u.1 standardV.1,max u.2.1 standardV.2.1,
    max u.2.2.1 standardV.2.2.1,min u.2.2.2 standardV.2.2.2)
  have l := positive hu hz h
  have r := positive V D standard_order
  have a : 0 < v.1 := lt_min l.1.1 r.1.1
  have b : 0 < v.2.2.2 := lt_min l.2.2.2.1 r.2.2.2.1
  obtain ⟨w,p,q,f⟩ := adjust (v := v) hu hz h a b
    (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) (min_le_left _ _)
  obtain ⟨y,_,s,g⟩ := adjust (v := v) V D standard_order a b
    (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) (min_le_right _ _)
  have row (v d e : Data) (i : Fin 6) : (cols v d i).1 = (cols v e i).1 := by
    fin_cases i <;> simp [cols]
  have vertical := ordered_vertical (final_order f) (final_order g) (row _ _ _)
  exact (transfer hu hz p q f).mp ((transfer p q p s vertical).mp
    ((transfer V D p s g).mpr standard_trefoil))

end Chamber

end
end Tame.Lift

namespace Tame.Triangle
open Filter Topology
noncomputable section

abbrev Coeff := ℝ × ℝ × ℝ × ℝ

def cols (v d : Coeff) : Fin 6 → ℝ × ℝ :=
  ![(1,0), (v.1,d.1), (v.2.1,d.2.1), (v.2.2.1,d.2.2.1),
    (v.2.2.2,d.2.2.2), (0,1)]

def nomD (a z w : ℝ) : Coeff := (0,z,w,a)

def tailPos (v : Coeff) : Prop :=
  0 < v.2.1 ∧ 0 < v.2.2.1 ∧ 0 < v.2.2.2

def markerCore (v d : Coeff) : Prop :=
  tailPos v ∧ tailPos d ∧ v.2.1*d.2.2.1 > v.2.2.1*d.2.1 ∧
    v.2.2.1*d.2.2.2 > v.2.2.2*d.2.2.1

def markerReady (v d : Coeff) : Prop :=
  markerCore v d ∧ 0 < v.1 ∧ v.1*d.2.1 > d.1*v.2.1

theorem core_open : IsOpen {p : Coeff × Coeff | markerCore p.1 p.2} := by
  simp only [markerCore, tailPos, gt_iff_lt, Set.ofPred_and]
  repeat' first | apply IsOpen.inter | apply isOpen_lt
  all_goals fun_prop

theorem ready_open : IsOpen {p : Coeff × Coeff | markerReady p.1 p.2} := by
  simp only [markerReady, gt_iff_lt, Set.ofPred_and]
  exact core_open.inter (by
    repeat' first | apply IsOpen.inter | apply isOpen_lt
    all_goals fun_prop)

theorem ready_of_height {v d : Coeff} (core : markerCore v d)
    (pos : 0 < v.1) (zero : d.1 = 0) : markerReady v d := by
  exact ⟨core,pos,by simpa [zero] using mul_pos pos core.2.1.1⟩

theorem direct_order {v d : Coeff} (ready : markerReady v d) (dp : 0 < d.1) :
    Model.Ordered (cols v d) := by
  obtain ⟨⟨⟨vz,vw,va⟩,⟨dz,dw,da⟩,zw,wa⟩,u,uz⟩ := ready
  exact Model.ordered_between_axes one_pos rfl u dp vz dz vw dw va da rfl one_pos
    uz ((mul_comm _ _).trans_lt zw) ((mul_comm _ _).trans_lt wa)

end
end Tame.Triangle

namespace Tame.Triangle
open Model Lift
noncomputable section

def point (A U W Z : Space) (r : Coeff) :=
  (-r.1) • U + r.2.1 • Z + r.2.2.1 • W - r.2.2.2 • A

def Normal (r : Coeff) : Prop := -r.1 + r.2.1 + r.2.2.1 - r.2.2.2 = 1

variable {v d : Coeff} {A U V W Z D : Space}

theorem frameMap_coordinates (A U W Z : Space) (hv : Normal v) :
    frameMap A U W Z 0 (toSpace (Chamber.decode v)) = point A U W Z v := by
  have h : Chamber.total v = 1 := hv
  obtain ⟨u,z,w,a⟩ := Chamber.decode_row v (by rw [h]; exact one_ne_zero)
  simp only [h, div_one, mul_one] at u z w a
  have e := frameMap_relative A U W Z 0 (toSpace (Chamber.decode v)) 0
  simp only [sub_zero,zero_mul,zero_add,one_mul] at e
  rw [e]
  simp [toSpace, ← u, ← w, ← a]
  rw [← z,point,neg_smul]

theorem coefficient_frame {P : Fin 6 → Space}
    (span : Submodule.span ℝ {P 1-P 0,P 3-P 0,P 4-P 0} = ⊤)
    (hv : Normal v) (hd : Normal d) (order : Model.Ordered (cols v d))
    (red : P 2 = point (P 0) (P 1) (P 3) (P 4) v)
    (blue : P 5 = point (P 0) (P 1) (P 3) (P 4) d) :
    ∃ E : Space ≃ᵃ[ℝ] Space, E ∘ Chamber.hex v d = P ∧
      0 < Chamber.total v ∧ 0 < Chamber.total d ∧ Ordered (Chamber.cols v d) := by
  have a : Chamber.total v = 1 := hv
  have b : Chamber.total d = 1 := hd
  have bij := (frameMap_bijective_iff (P 0) (P 1) (P 3) (P 4) 0).mpr span
  refine ⟨AffineEquiv.ofBijective bij, funext (frame_image P
      ((frameMap_coordinates _ _ _ _ hv).trans red.symm)
      ((frameMap_coordinates _ _ _ _ hd).trans blue.symm)),
    a.symm ▸ one_pos,b.symm ▸ one_pos,?_⟩
  simpa only [Chamber.cols,a,b,cols] using order

theorem coefficient_certificate (span : Submodule.span ℝ {U-A,W-A,Z-A} = ⊤)
    (hv : Normal v) (hd : Normal d) (order : Model.Ordered (cols v d))
    (red : V = point A U W Z v) (blue : D = point A U W Z d) :
    Minor.Certified ![A,U,V,W,Z,D] := by
  obtain ⟨E,eq,vp,dp,ord⟩ := coefficient_frame (P := ![A,U,V,W,Z,D]) span hv hd order red blue
  rw [← eq]
  rw [Chamber.cols_decode vp.ne' dp.ne'] at ord
  exact (ordered_certificate (one_div_pos.mpr vp) (one_div_pos.mpr dp) ord).affine E

end
end Tame.Triangle

end
