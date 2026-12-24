module

public import StrongBarrierCore
public import ShapeAdjustedLimit
public import StrongReachDef

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box.ConeTest
open Set Filter Topology Split
noncomputable section

variable {K : Knot} (D : ConeTest K) (f : Schedule D.τ)

set_option maxHeartbeats 1000000 in
theorem barrier_pick {L : Time → PairLevel} {t₀ : Time} {Z : Set FourPoints}
    (resp : D.AdjustedMoves f L) {R : ConeTest K} (bar : R.Removed Z)
    (mark : Chart (D.vary f (L t₀)) R) (budget : D.η = R.η) {ι : Type*}
    (tag : ↥(D.sweep f L ∪ ({t₀} ×ˢ Z : Set StageFrame)) → ι) (lc : IsLocallyConstant tag) (cl : Continuous L)
    (t : ι → Time) (ht : ∀ i, (t i).val ∈ Ioo (0:ℝ) 1)
    (F : ι → Probe)
    (a₀ : ι) (fixed : ∀ x, x.val ∈ ({t₀} ×ˢ Z : Set StageFrame) → tag x = a₀)
    (time : t a₀ = t₀) (empty : F a₀ = blank) :
    ∃ (a : ι) (x : (D.vary f (L (t a))).S),
      tag ⟨(t a,vertices K D.w x.val.1), Or.inl ((D.vary f (L (t a))).base x).property⟩ = a ∧
      (t a,vertices K D.w x.val.1) ∉ ({t₀} ×ˢ Z : Set StageFrame) ∧
      x ∈ (D.vary f (L (t a))).reached (F a) := by
  classical
  let X := D.sweep f L ∪ ({t₀} ×ˢ Z : Set StageFrame)
  have compact : IsCompact X := (D.sweep_compact f cl).union (isCompact_singleton.prod bar.compact)
  obtain ⟨s,g,mem,c,p,u,n⟩ := tag_weights compact tag lc a₀
  let T (y : StageFrame) := ∑ a ∈ s, g a y • (t a).val
  have mid (y) : T y ∈ Ioo (0:ℝ) 1 :=
    (convex_Ioo (𝕜 := ℝ) 0 1).sum_mem (fun a _ => p y a) (u y) (fun a _ => ht a)
  let Q (y : StageFrame) := y.1.val - T y
  have cQ : Continuous Q := continuous_fst.subtype_val.sub
    (continuous_finsetSum _ fun a _ => (c a).smul continuous_const)
  have neg (v) : Q (0,v) < 0 := sub_neg.mpr (mid _).1
  have pos (v) : 0 < Q (1,v) := sub_pos.mpr (mid _).2
  let G : FrameField := fun i y => ∑ a ∈ s, g a y.1 • (F a).val i (y.1.2,y.2)
  have cG (i) : Continuous (G i) := continuous_finsetSum _ fun a _ =>
    ((c a).comp continuous_fst).smul
      (((F a).property i).comp (continuous_fst.snd.prodMk continuous_snd))
  have agree (q : X) : ∀ᶠ y in 𝓝 q.val, Q y = y.1.val - (t (tag q)).val ∧
      ∀ i r, G i (y,r) = (F (tag q)).val i (y.2,r) := by
    filter_upwards [n q] with y h
    simp [G,Q,T,h,ite_smul,mem]
  have lock : ∀ v ∈ Z, ∀ᶠ y in 𝓝 ((t₀,v) : StageFrame), Q y = y.1.val - t₀.val ∧
      ∀ i r, G i (y,r) = 0 := by
    intro v hv
    let q : X := ⟨(t₀,v),Or.inr ⟨rfl,hv⟩⟩
    have eq := fixed q ⟨rfl,hv⟩
    filter_upwards [agree q] with y hy
    rw [eq,time,empty] at hy
    exact hy

  obtain ⟨w,bd,on,frozen⟩ := bar.cutoff Q G lock
  obtain ⟨J,cJ,nb,off,miss⟩ := bar.remove
  let H (a : ℝ) : FrameField := fun i y =>
    a • G i y + w y.1 • J i (y.1.2,y.2)
  have ch (i) : Continuous (fun x : ℝ × StageFrame × ℝ => H x.1 i x.2) :=
    (continuous_fst.smul ((cG i).comp continuous_snd)).add
      ((w.continuous.comp continuous_snd.fst).smul
        ((cJ i).comp (continuous_snd.fst.snd.prodMk continuous_snd.snd)))
  have size (i y r) (hr : r ∈ Icc 0 (lastStation K)) : ‖H 0 i (y,r)‖ < D.η := by
    rw [budget]
    simp only [H,zero_smul,zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (bd y).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (bd y).2).trans (nb _ _ _ hr)).trans_lt
      (half_lt_self R.he)
  have remove (a u) (z : TestPoint D.τ)
      (hit : z ∈ (D.vary f (L u)).shifted (observed (H a) u) 1)
      (eq : Q (u,vertices K D.w z.1) = 0) :
      (u,vertices K D.w z.1) ∉ ({t₀} ×ˢ Z : Set StageFrame) ∧
        ∀ i r, H a i ((u,vertices K D.w z.1),r) = a • G i ((u,vertices K D.w z.1),r) := by
    let v := vertices K D.w z.1
    have avoid : (u,v) ∉ ({t₀} ×ˢ Z : Set StageFrame) := by
      rintro ⟨(rfl : u = t₀),hv⟩
      have zero := (frozen _ v ((on _ hv).trans_ne one_ne_zero) eq).2
      have h : z ∈ (D.vary f (L u)).shifted J 1 := by
        apply replaceField hit
        intro i r
        change (1:ℝ) • (a • G i ((u,v),r) + w (u,v) • J i (v,r)) = (1:ℝ) • J i (v,r)
        rw [zero,on _ hv,smul_zero,zero_add,one_smul]
      obtain ⟨shift,same⟩ := mark.moved h
      exact miss _ shift (same.symm ▸ hv)
    refine ⟨avoid,fun i r => add_eq_left.mpr ?_⟩
    change w (u,v) • J i (v,r) = 0
    by_cases zero : w (u,v) = 0
    · rw [zero,zero_smul]
    rw [off i _ (fun hv => avoid ⟨(frozen _ _ zero eq).1,hv⟩),smul_zero]
  obtain ⟨b,z,⟨hit,zero⟩,near⟩ := resp.contact_limit cl H ch size Q cQ neg pos
  obtain ⟨out,pure⟩ := remove 0 b z hit zero
  have orig : z ∈ (D.vary f (L b)).S := by
    rw [← shifted_zero _ (observed G b)]
    exact replaceField hit fun i r => (one_smul _ _).trans (pure i r)
  let q : X := ⟨(b,vertices K D.w z.1),Or.inl ((D.vary f (L b)).base ⟨z,orig⟩).property⟩
  have hb : b = t (tag q) := Subtype.ext
    (sub_eq_zero.mp ((agree q).self_of_nhds.1.symm.trans zero))
  have cp : Continuous (fun p : ℝ × Time × TestPoint D.τ => (p.2.1,vertices K D.w p.2.2.1)) :=
    continuous_snd.fst.prodMk ((vertices_continuous K D.w).comp continuous_snd.snd.fst)
  have locked := near.and_eventually ((cp.tendsto (0,b,z)).eventually (agree q))
  have reach : z ∈ closure {x | ∃ a : ℝ, 0 < a ∧
      x ∈ (D.vary f (L (t (tag q)))).shifted (F (tag q)).val a} := by
    apply mem_closure_iff_frequently.mpr
    apply (continuous_snd.snd.tendsto ((0:ℝ),b,z)).frequently
    apply locked.mono
    rintro ⟨a,u,y⟩ ⟨⟨pos,hit,zero⟩,eq,fields⟩
    have e : u = t (tag q) := Subtype.ext (sub_eq_zero.mp (eq.symm.trans zero))
    refine ⟨a,pos,?_⟩
    rw [← e]
    exact replaceField hit fun i r => (one_smul _ _).trans
      (((remove a u y hit zero).2 i r).trans (congrArg (a • ·) (fields i r)))
  generalize ha : tag q = label at hb reach
  subst b
  exact ⟨label,⟨z,orig⟩,ha,out,reach⟩

end
end Tame.Ray.Box.ConeTest

end
