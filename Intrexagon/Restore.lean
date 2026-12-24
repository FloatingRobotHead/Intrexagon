module

public import Intrexagon.OrdinaryGuards

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {p a b c i j k x y l r : ℝ} {f : ℝ → Strip} {I P Q : Set ℝ} {F : Set Strip} {δ ε : ℝ}
  {M N : Strip ≃ₜ Strip} {u v : Z}

def fence (u : Z) (δ a : ℝ) := wall u δ ∪ {x : Strip | x.1 ≤ a}

theorem PairFrame.right_gap {L R : ℝ} (h : PairFrame f L l r R)
    (k : IsCompact I) (s : I ⊆ Icc L R) (n : r ∉ I) :
    ∃ z w, (f r).1 ∈ Ioo z w ∧ ∀ i ∈ I, (f i).2 = (f r).2 → (f i).1 ∉ Icc z w := by
  have e : f r ∉ f '' I := by
    rintro ⟨i,m,a⟩
    exact n (h.inj (s m) h.cuts.2 a ▸ m)
  have o := (k.image_of_continuousOn (h.cont.mono s)).isClosed.isOpen_compl
  have c : Continuous (fun x : ℝ => (x,(f r).2)) := continuous_id.prodMk continuous_const
  obtain ⟨z,w,_,u,b⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((o.preimage c).mem_nhds (show ((f r).1,(f r).2) ∈ (f '' I)ᶜ from e))
  exact ⟨z,w,Icc_mem_nhds_iff.mp u,fun i m y v => b v ⟨i,m,Prod.ext rfl y⟩⟩

theorem Horizontal.trans (a : Horizontal F M) (b : Horizontal F N) :
    Horizontal F (M.trans N) :=
  ⟨a.approx.trans b.approx,fun x => (b.height _).trans (a.height x),fixed_trans a.fixed b.fixed⟩

theorem Horizontal.symm (a : Horizontal F M) : Horizontal F M.symm := by
  refine ⟨a.approx.symm,?_,?_⟩
  · intro x
    exact (a.height (M.symm x)).symm.trans (congrArg Prod.fst (M.apply_symm_apply x))
  exact fun _ m => M.symm_apply_eq.mpr (a.fixed m).symm

variable {S : ℝ → ℝ → Prop}

theorem Restorable.footprint (a : Restorable f I (adverse f P Q) F u M)
    (k : Pieces f I P Q) : ErrorFootprint (M ∘ f) P Q ⊆ insert u (ErrorFootprint f P Q) := by
  rintro _ ⟨i,⟨m,j,n,l,e⟩,rfl⟩
  apply or_iff_not_imp_left.mpr
  intro y
  simp only [Function.comp_apply,a.height] at l e y ⊢
  obtain ⟨sj,si⟩ := a.rigid (k.last n) (k.first m) ⟨n,m,l⟩ e.symm (e.symm.trans_ne y) k.cont
  rw [si.at_point (k.first m),sj.at_point (k.last n)] at e
  exact ⟨i,⟨m,j,n,l,e⟩,(congrArg Prod.snd (si.at_point (k.first m))).symm⟩

theorem JointData.exhaust {J : Camera} {K : Knot} {t L R : ℝ} {B : Set ℝ}
    (h : JointData J K p L l t r R r f)
    (cf : IsClosed F) (fr : Clear.Free f (Icc L R) F (f r).2)
    (v : ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) r {r} ∅ B) :
    ∃ M, Exhausted f (Icc L R) (Ioo l r) (wings L l r R) r F B M ∧
      Restorable f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F (f r).2 M := by
  exact h.exhaust_cover h.joint cf fr v

end
end Tame.Level

end
