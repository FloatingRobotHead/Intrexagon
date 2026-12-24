module
public import PLFace

@[expose] public section
namespace WeakSakuma.Terminal.HalfSquare
open Tame.Poly Set Topology Function
noncomputable section

theorem pl_arc_extension {u : Side → Rim} (eu : IsEmbedding u) :
    ∃ e : Rim ≃ₜ Rim, (∀ s : Side, e (bottom s) = u s) ∧
      ∀ k : Plane → Plane, (∀ x : Rim, k x.val = (e x).val) →
        Form (range rim \ range (fun s : Side => (bottom s).val)) k := by
  obtain ⟨g,hg,A,B,m⟩ := arc_extension
    (square.symm.continuous.comp (eu.continuous.comp side_cont))
    (square.symm.injective.comp (eu.injective.comp side_bij.1))
  let e := (start.symm.trans g).trans square
  refine ⟨e,?_,?_⟩
  · intro s
    obtain ⟨t,rfl⟩ := side_bij.2 s
    change square (g (start.symm (bottom (side t)))) = u (side t)
    rw [← start_side,start.symm_apply_apply,hg]
    exact square.apply_symm_apply _
  intro k hk
  have p : Form (range rim) (fun x => squareRead (-x)) :=
    (squareRead_form univ).comp (Writes.ident (range rim) id).neg (mapsTo_univ _ _)
  refine ((rim_form ((Writes.const _ id A).add (p.mul B))
    (isCompact_range rim_cont)).mono sdiff_subset).congr ?_
  intro x hx
  obtain ⟨s,rfl⟩ := hx.1
  obtain ⟨t,ht,eq⟩ := AddCircle.eq_coe_Ico (start.symm (square s))
  have h : start (modOne t) = square s := (congrArg start eq).trans (start.apply_symm_apply _)
  have high : 1/4 < t := by
    by_contra! small
    have p : (0:ℝ) < 4 := by norm_num
    let a : I := ⟨4*t,(unitInterval.mul_pos_mem_iff p).mpr ⟨ht.1,small⟩⟩
    have at' : a.val/4 = t := mul_div_cancel_left₀ _ p.ne'
    apply hx.2
    refine ⟨side a,?_⟩
    change (bottom (side a)).val = rim s
    rw [← start_side,at',h]
    rfl
  have ht' : t ∈ Ioo (1/4:ℝ) 1 := ⟨high,ht.2⟩
  have read : squareRead (-(start (modOne t)).val) = t := by
    change squareRead (- -(square (modOne t)).val) = t
    unfold modOne
    rw [neg_neg,square_apply ⟨ht.1,ht.2.le⟩,squareRead_left ht]
  change rim (modOne (A + B * squareRead (-(square s).val))) = k (square s).val
  rw [hk,← h,read]
  change _ = rim (g (start.symm (start (modOne t))))
  rw [start.symm_apply_apply,m t ht']

end
end WeakSakuma.Terminal.HalfSquare
end
