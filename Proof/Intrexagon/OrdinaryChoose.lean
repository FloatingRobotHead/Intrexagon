module

public import Intrexagon.OrdinaryExtrema

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Placed Chord Support
noncomputable section

variable {J : Camera} {K : Knot} {p t a b c d i j k l r x y z u v w s L R : ℝ}

theorem OrdArc.choose (s : OrdArc J K p L t R) (q : QuietAxis J K p L t R)
    (b : Across t (StraddleB J K p .plane)) (f : Across t (StraddleF J K p .plane))
    {u w : ℝ} (ut : u < t) (tw : t < w) :
    ∃ l ∈ Ioo (max L u) t, ∃ r ∈ Ioo t (min R w), Shape J K p .plane L l t r R (fun _ => False) := by
  apply s.choose_cut (fun lt => s.Fcompact q lt) (fun tr => s.Bcompact q tr) _ b f ut tw
  intro x xt
  have u : ∀ᶠ l in 𝓝 t, ∀ z ∈ Icc L x ×ˢ Icc t R,
      ¬ (StraddleB J K p .plane z.1 z.2 ∧ proj J K p z.1 = proj J K p l) := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    rintro ⟨i,j⟩ ⟨mi,mj⟩
    apply not_frequently.mp
    intro bad
    have ij := mi.2.trans_lt (xt.trans_le mj.1)
    have act := s.limitB mi.1 ij mj.2 ((continuous_snd.tendsto (t,i,j)).frequently
      (bad.mono fun _ h => h.1))
    have im : i ∈ Icc L R := ⟨mi.1,ij.le.trans mj.2⟩
    apply q i im j ⟨mi.1.trans ij.le,mj.2⟩ ij (.inl act)
    have ct := view_ct (s.live t ⟨s.lt.le,s.tr.le⟩)
    exact tendsto_nhds_unique_of_frequently_eq
      ((view_ct (s.live i im)).tendsto.comp ((continuous_fst.comp continuous_snd).tendsto (t,i,j)))
      (ct.tendsto.comp (continuous_fst.tendsto (t,i,j))) (bad.mono fun _ v => v.2)
  filter_upwards [u] with l hl _ i mi j mj h e
  exact lt_of_not_ge fun a => hl (i,j) ⟨⟨mi.1,a⟩,Ioc_subset_Icc_self mj⟩ ⟨h,e⟩

end
end Tame.Level

end
