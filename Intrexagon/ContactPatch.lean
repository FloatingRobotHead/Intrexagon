module

public import Intrexagon.EjectFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

variable {b e p i j : ℝ} {D : Set ℝ} {f : ℝ → Strip} {J : Camera} {K : Knot}

theorem weak_patch (h : ¬ OrdinaryFull J K p j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (j,i), ¬ OrdinaryFull J K p w.1 w.2 := by
  obtain ⟨U,miss⟩ := not_forall.mp h
  let r : ℝ × ℝ → Chord.Data := fun w => (w.1,w.2,0,U)
  have c : Continuous r := by unfold r; fun_prop
  have m : r (j,i) ∉ closure (differences J K p) := fun m => miss (fixed_iff.mpr m)
  filter_upwards [(c.tendsto (j,i)).eventually
    (isClosed_closure.isOpen_compl.eventually_mem m)] with w n v using n (fixed_iff.mp (v U))

theorem Bond.patch (h : Bond J K p j i) (n : ordinate J K p j ≠ 0)
    (a : ¬ OrdinaryFull J K p j i) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (j,i), proj J K p w.1 = proj J K p w.2 →
      proj J K p w.1 ∈ Graph.weak J K p (Graph.ordinary J K p) := by
  obtain ⟨l,v,f⟩ := h.low.near tendsto_const_nhds (continuous_fst.tendsto (j,i))
  obtain ⟨g,y,_⟩ := h.high.near tendsto_const_nhds (continuous_snd.tendsto (j,i))
  filter_upwards [l,g,v.eventually_lt y h.lt,f.snd_nhds.eventually_ne n,weak_patch a]
    with w k m p z e eq
  exact ⟨_,z,_,⟨k,m,eq,p⟩,e,rfl⟩

theorem OrdinaryContact.patch (h : OrdinaryContact J K p f D i j) :
    ∃ H : Z ≃ₜ Z, ∃ m : ℝ, 0 ≤ m ∧
      ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
        Clear.Missing f H m w.1 w.2 ∧
          ((f w.1).2 = (f w.2).2 → (f w.1).2 ∈ Graph.weak J K p (Graph.ordinary J K p)) := by
  obtain ⟨a,d,n,e,y⟩ := h.cone
  refine ⟨Clear.frame a d e,n,Nat.cast_nonneg _,?_⟩
  have g := h.aligned.patch (h.aligned.on.trans_ne h.off) h.weak
  have eq : ∀ᶠ w : ℝ × ℝ in 𝓝[D ×ˢ D] (j,i),
      (f w.1).2 = proj J K p w.1 ∧ (f w.2).2 = proj J K p w.2 := by
    rw [nhdsWithin_prod_eq]
    exact Filter.Eventually.prod_mk h.low h.high
  filter_upwards [y,eq,g.filter_mono nhdsWithin_le_nhds] with w k b l
  exact ⟨k,fun x => b.1.symm ▸ l (b.1.symm.trans (x.trans b.2))⟩

end
end Tame.Level

end
