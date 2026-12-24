module

public import Intrexagon.ShiftLevel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed Support Level
noncomputable section

def differences (J : Camera) (K : Knot) (p : ℝ) : Set Data :=
  {w | 0 < w.2.2.1 ∧ proj J K p w.1 = proj J K p w.2.1 + w.2.2.1 • w.2.2.2}

variable {J : Camera} {K : Knot} {p a c k : ℝ} {U : Pt}

theorem fixed_iff : Fixed J K p a c U ↔ (a,c,0,U) ∈ closure (differences J K p) := by
  constructor
  · rintro ⟨u,w,ε,G,cu,cw,ce,cg,hit⟩
    have lim : Tendsto (fun n => (u n,w n,ε n,G n)) atTop (𝓝 (a,c,0,U)) :=
      cu.prodMk_nhds (cw.prodMk_nhds (ce.prodMk_nhds cg))
    exact mem_closure_of_tendsto lim hit
  intro h
  have often : ∃ᶠ w in 𝓝 (a,c,(0:ℝ),U), w ∈ differences J K p := by
    rw [frequently_iff]
    exact fun s => mem_closure_iff_nhds.mp h _ s
  obtain ⟨s,cs,ok⟩ := exists_seq_forall_of_frequently often
  exact ⟨_,_,_,_,cs.fst_nhds,cs.snd_nhds.fst_nhds,cs.snd_nhds.snd_nhds.fst_nhds,
    cs.snd_nhds.snd_nhds.snd_nhds,Eventually.of_forall ok⟩

theorem fixed_limit {ι : Type} {l : Filter ι} [l.NeBot] {u w : ι → ℝ} {G : ι → Pt}
    (cu : Tendsto u l (𝓝 a)) (cw : Tendsto w l (𝓝 c)) (cg : Tendsto G l (𝓝 U))
    (e : ∀ᶠ n in l, Fixed J K p (u n) (w n) (G n)) : Fixed J K p a c U := by
  have lim : Tendsto (fun n => (u n,w n,(0:ℝ),G n)) l (𝓝 (a,c,0,U)) :=
    cu.prodMk_nhds (cw.prodMk_nhds (tendsto_const_nhds.prodMk_nhds cg))
  exact fixed_iff.mpr (isClosed_closure.mem_of_tendsto lim
    (e.mono fun _ h => fixed_iff.mp h))

theorem all_of_strict (e : ∀ U : Pt, U.2 ≠ 0 → Fixed J K p a c U) :
    OrdinaryFull J K p a c := by
  intro U
  by_cases z : U.2 = 0
  · have lim : Tendsto (fun n => (U.1,scale n)) atTop (𝓝 U) := by
      have e : U = (U.1,0) := Prod.ext rfl z
      exact e.symm ▸ (show Tendsto (fun n => (U.1,scale n)) atTop (𝓝 (U.1,0)) from
        tendsto_const_nhds.prodMk_nhds scale_small)
    exact fixed_limit tendsto_const_nhds tendsto_const_nhds lim
      (Eventually.of_forall fun n => e _ (scale_pos n).ne')
  exact e U z

theorem Lateral.full (h : Lateral J K p) (f : Frozen J K p)
    (ha : front J K p a) (hc : front J K p c)
    (same : proj J K p a = proj J K p c) (ne : alt J K p a ≠ alt J K p c)
    (height : (proj J K p c).2 = k)
    (both : Full (level J K p k) a c) : OrdinaryFull J K p a c := by
  apply all_of_strict
  intro U nz
  apply h.fixed f ha hc same ne height
  exact nz.lt_or_gt.elim (fun l => Or.inr ⟨l,both.2⟩) (fun r => Or.inl ⟨r,both.1⟩)

theorem ordinary_limit {ι : Type} {l : Filter ι} [l.NeBot] {u w : ι → ℝ}
    (cu : Tendsto u l (𝓝 a)) (cw : Tendsto w l (𝓝 c))
    (e : ∀ᶠ n in l, OrdinaryFull J K p (u n) (w n)) : OrdinaryFull J K p a c :=
  fun U => fixed_limit cu cw tendsto_const_nhds (e.mono fun _ h => h U)

end
end Tame.Chord

end
