module
public import ClipBlend
public import FaceTests

@[expose] public section
namespace WeakSakuma.Position
open Set Topology Function Filter
noncomputable section

private def tilt (C D A B P Q : R3) (δ a b : ℝ) :=
  D-C + δ • (a • (B-A)) + δ • (b • (Q-P))

private theorem tilt_stable (C D A B P Q : R3) (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
    vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      0 < vol (tilt C D A B P Q δ a b) ((1-s) • A + s • B) ((1-t) • P + t • Q) *
        vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) := by
  let K := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let F := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
    vol (tilt C D A B P Q p.1 p.2.1 p.2.2.1)
      ((1-p.2.2.2.1) • A + p.2.2.2.1 • B) ((1-p.2.2.2.2) • P + p.2.2.2.2 • Q)
  have hk : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have cf : Continuous F := vol_cont (by unfold tilt; fun_prop) (by fun_prop) (by fun_prop)
  have uniform : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ p ∈ K, 0 < F (δ,p) * F (0,p) := by
    apply hk.eventually_forall_of_forall_eventually
    rintro ⟨a,b,s,t⟩ ⟨_,_,hs,ht⟩
    have nonzero : F (0,a,b,s,t) ≠ 0 := by simpa [F,tilt] using nz s hs t ht
    exact (cf.mul (cf.comp (continuous_const.prodMk continuous_snd))).continuousAt.eventually_const_lt
      (mul_self_pos.mpr nonzero)
  filter_upwards [uniform.filter_mono nhdsWithin_le_nhds] with δ hδ a ha b hb s hs t ht
  simpa [F,tilt] using hδ (a,b,s,t) ⟨ha,hb,hs,ht⟩

theorem joinMap_regular (C D A B P Q : R3)
    (nz : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      vol (D-C) ((1-s) • A + s • B) ((1-t) • P + t • Q) ≠ 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∀ t r u v w z : ℝ, joinMap δ C D A B P Q t u v = joinMap δ C D A B P Q r w z →
        t = r ∧ u = w ∧ v = z) ∧
      (∀ t : ℝ, ∀ u ∈ Icc (-1:ℝ) 1, ∀ v ∈ Icc (-1:ℝ) 1,
        (0 < t → 0 < vol (joinMap δ C D A B P Q t u v-C) A P * vol (D-C) A P) ∧
        (t < 1 → 0 < vol (joinMap δ C D A B P Q t u v-D) B Q * vol (C-D) B Q)) := by
  filter_upwards [tilt_stable C D A B P Q nz,self_mem_nhdsWithin] with δ hδ hpos
  have pos : 0 < δ := hpos
  have sec (t r u v w z s p : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1)
      (cu : cut r u - cut r w = (u-w)*s) (cv : cut r v - cut r z = (v-z)*p) :
      ∃ X : R3, 0 < vol X ((1-s) • A + s • B) ((1-p) • P + p • Q) *
          vol (D-C) ((1-s) • A + s • B) ((1-p) • P + p • Q) ∧
        joinMap δ C D A B P Q t u v - joinMap δ C D A B P Q r w z =
          (t-r) • X + (δ*(u-w)) • ((1-s) • A + s • B) -
            (-(δ*(v-z))) • ((1-p) • P + p • Q) := by
    obtain ⟨a,ha,ea⟩ := cut_width_slope t r u
    obtain ⟨b,hb,eb⟩ := cut_width_slope t r v
    refine ⟨_,hδ a ha b hb s hs p hp,?_⟩

    have delta (A B : R3) (u w a s : ℝ) (l : cut t u - cut r u = (t-r)*a)
        (m : cut r u - cut r w = (u-w)*s) :
        δ • blend t u A B - δ • blend r w A B =
          (t-r) • (δ • (a • (B-A))) + (δ*(u-w)) • ((1-s) • A + s • B) := by
      have d : cut t u - cut r w = (t-r)*a + (u-w)*s := by
        rw [← l,← m,sub_add_sub_cancel]
      rw [← smul_sub,blend,blend,add_sub_add_comm,← sub_smul,← sub_smul,sub_sub_sub_comm,d,
        ← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module',
        smul_comm (t-r) δ,mul_smul,← smul_add,sub_smul,sub_add_eq_add_sub,
        add_sub_assoc,← smul_sub,add_smul,mul_smul,mul_smul,smul_add (u-w),
        add_comm _ ((u-w) • A),add_left_comm]
    rw [joinMap,joinMap,add_sub_add_comm,add_sub_add_comm,delta A B u w a s ea cu,
      delta P Q v z b p eb cv,← AffineMap.lineMap_apply_module,
      ← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module',add_sub_add_right_eq_sub,← sub_smul,
      tilt,smul_add (t-r),smul_add (t-r),neg_smul,sub_neg_eq_add,
      ← add_assoc ((t-r) • (D-C)),← add_assoc,add_right_comm _ ((δ*(u-w)) • _)]
  constructor
  · intro t r u v w z eq
    obtain ⟨s,hs,e⟩ := cut_height_slope r u w
    obtain ⟨p,hp,f⟩ := cut_height_slope r v z
    obtain ⟨X,hX,dx⟩ := sec t r u v w z s p hs hp e f
    rw [eq,sub_self] at dx
    have coords := transverse_zero (left_ne_zero_of_mul hX.ne') dx
    exact ⟨sub_eq_zero.mp coords.1,sub_eq_zero.mp ((mul_eq_zero.mp coords.2.1).resolve_left pos.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp coords.2.2)).resolve_left pos.ne')⟩
  intro t u hu v hv
  have side (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) (cu : cut r u = r*u) (cv : cut r v = r*v) :
      ∃ k > 0, vol (joinMap δ C D A B P Q t u v - ((1-r) • C + r • D))
        ((1-r) • A + r • B) ((1-r) • P + r • Q) *
        vol (D-C) ((1-r) • A + r • B) ((1-r) • P + r • Q) = (t-r)*k := by
    have zero : cut r 0 = 0 := by
      rw [cut,min_eq_left hr.1,max_eq_right (neg_nonpos.mpr hr.1)]
    obtain ⟨X,hX,dx⟩ := sec t r u v 0 0 r r hr hr
      (by rw [zero,sub_zero,sub_zero,cu,mul_comm]) (by rw [zero,sub_zero,sub_zero,cv,mul_comm])
    have e : joinMap δ C D A B P Q r 0 0 = (1-r) • C + r • D := by simp [joinMap,blend,zero]
    rw [e] at dx
    have det := left_ne_zero_of_mul hX.ne'
    exact ⟨_,hX,by rw [(div_eq_iff det).mp (volume_coordinates dx det).1,mul_assoc]⟩
  constructor
  · intro ht
    obtain ⟨k,hk,e⟩ := side 0 ⟨le_rfl,zero_le_one⟩ (by simp [cut_zero]) (by simp [cut_zero])
    simpa using (mul_pos (sub_pos.mpr ht) hk).trans_eq e.symm
  intro ht
  obtain ⟨k,hk,e⟩ := side 1 ⟨zero_le_one,le_rfl⟩ (by rw [cut_one hu,one_mul]) (by rw [cut_one hv,one_mul])
  have neg := e.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr ht) hk)
  have rev := vol_rev C D B Q
  rw [rev,mul_neg,neg_pos]
  simpa using neg

end
end WeakSakuma.Position
end
