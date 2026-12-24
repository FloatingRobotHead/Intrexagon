module

public import Intrexagon.Collision

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Metric Filter Topology Turn Function
noncomputable section

variable {A B : Set Strip} {u : Z}

namespace Speed
variable (d : Speed A B u)

def propose (n : Z) (x : Event × ℝ) : Pair :=
  (d.liftAt x.1,x.1.1.1,x.1.1.2+x.2 • n)

theorem propose_cont (n : Z) : Continuous (d.propose n) :=
  (d.lift_cont.comp continuous_fst).prodMk (continuous_fst.fst.fst.prodMk
    (continuous_fst.fst.snd.add (continuous_snd.smul continuous_const)))

def forbidden (n : Z) : Set (Event × ℝ) :=
  {x | x.1.2 ∈ Ioo (0:ℝ) 1}ᶜ ∪ d.propose n ⁻¹' along A B n

theorem safe (n : Z) {e : Event} (t : e.2 ∈ Ioo (0:ℝ) 1)
    (a : d.recover e ∉ closure (along A B n)) :
    (e,0) ∉ closure (d.forbidden n) := by
  have op : IsOpen {x : Event × ℝ | x.1.2 ∈ Ioo (0:ℝ) 1} :=
    isOpen_Ioo.preimage continuous_fst.snd
  rw [forbidden,closure_union,op.isClosed_compl.closure_eq]
  rintro (h|h)
  · exact h t
  have v := (d.propose_cont n).closure_preimage_subset (along A B n) h
  apply a
  change d.propose n (e,0) ∈ closure (along A B n) at v
  simpa only [propose,recover,zero_smul,add_zero,Prod.mk.eta] using v

theorem patches (ca : IsCompact A) (cb : IsCompact B) (meet : MeetAt A B u)
    (h : NoRay A B) :
    ∃ (ι : Type) (P : Patches Event ι), d.crashes ⊆ ⋃ i, P.D i ∧
      ∀ i, P.F i = d.forbidden (P.n i) := by
  obtain ⟨ι,E,n,g,di,sub⟩ := h.parts ca cb
  let D (i : ι) := d.crashes ∩ d.recover ⁻¹' E i
  have apart : Pairwise (Disjoint on D) :=
    fun _ _ ne => disjoint_left.mpr fun _ a b => disjoint_left.mp (di ne) a.2 b.2
  have sep (i : ι) (e : Event) (a : e ∈ D i) : e ∉ closure ((⋃ j, D j) \ D i) := by
    let C := d.recover ⁻¹' (closure (bad A B) \ E i)
    have c : IsClosed C := (g i).2.1.preimage d.recover_cont
    have inc : (⋃ j, D j) \ D i ⊆ C := by
      rintro x ⟨b,nx⟩
      obtain ⟨j,q,_⟩ := mem_iUnion.mp b
      exact ⟨subset_closure (d.crashes_bad meet q).2,fun v => nx ⟨q,v⟩⟩
    exact fun m => (closure_minimal inc c m).2 a.2
  have good (i : ι) (x : Event) (a : x ∈ D i) :
      (x,0) ∉ closure (d.forbidden (n i).val) :=
    d.safe _ (d.crashes_bad meet a.1).1 ((g i).2.2 a.2)
  let P : Patches Event ι :=
    ⟨D,fun i => (n i).val,fun i => d.forbidden (n i).val,fun i => (n i).property,apart,sep,good⟩
  refine ⟨ι,P,?_,fun _ => rfl⟩
  intro x hx
  obtain ⟨i,a⟩ := mem_iUnion.mp (sub (d.crashes_bad meet hx).2)
  exact mem_iUnion.mpr ⟨i,hx,a⟩

end Speed

namespace Patches
variable {ι : Type} (P : Patches Event ι)

theorem drift_active {x : Event} (h : P.drift u x ≠ 0) :
    ∃ i k, 0 < k ∧ P.drift u x = k • P.n i ∧ (x,k) ∉ P.F i := by
  rcases P.cases_vec x with z|⟨i,_,e⟩
  · exact (h (by simp [drift,z])).elim
  let k := (1/100:ℝ) * (radius u x.1.2 * P.amp i x)
  have form : P.drift u x = k • P.n i := by rw [drift,e,smul_smul,smul_smul,mul_assoc]
  have nn : 0 ≤ k := mul_nonneg (by norm_num) (mul_nonneg (radius_nn _ _) (P.nn _ _))
  have pos := nn.lt_of_ne (by rintro n; exact h (by rw [form,← n,zero_smul]))
  have lt : k < P.amp i x := by
    have t : 0 < radius u x.1.2 * P.amp i x := pos_of_mul_pos_right pos (by norm_num : (0:ℝ) ≤ 1/100)
    exact (mul_lt_of_lt_one_left t (by norm_num : (1/100:ℝ) < 1)).trans_le
      (mul_le_of_le_one_left (P.nn i x) (radius_bd u x.1.2))
  exact ⟨i,k,pos,form,P.avoids _ _ nn lt⟩

end Patches

end
end Tame.Flow

end
