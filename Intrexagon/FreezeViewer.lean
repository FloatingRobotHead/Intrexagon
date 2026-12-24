module

public import Intrexagon.ResidualTests
public import Intrexagon.OffGuard

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Chord
open Filter Topology Set Placed
noncomputable section

abbrev Data := ℝ × ℝ × ℝ × Pt

def finite (J : Camera) (K : Knot) (p : ℝ) (w : Data) :=
  front J K p w.1 ∧ front J K p w.2.1 ∧ 0 < w.2.2.1 ∧
    proj J K p w.1 = proj J K p w.2.1 + w.2.2.1 • w.2.2.2

def Frozen (J : Camera) (K : Knot) (p : ℝ) :=
  ∀ a c U, front J K p a → front J K p c → Aim J K p a c U → Fixed J K p a c U

variable {J : Camera} {K : Knot} {p a c : ℝ} {U : Pt}

theorem finite_open (J : Camera) (K : Knot) (W : Set Data) (op : IsOpen W) :
    IsOpen {p | ∃ w ∈ W, finite J K p w} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨⟨a,c,ε,U⟩,mem,h,k,pos,eq⟩
  change front J K p a at h
  change front J K p c at k
  change 0 < ε at pos
  change proj J K p a = proj J K p c + ε • U at eq
  obtain ⟨l,_,f⟩ := h.near tendsto_id tendsto_const_nhds
  obtain ⟨r,_,g⟩ := k.near tendsto_id tendsto_const_nhds
  let G q := ε⁻¹ • (proj J K q a - proj J K q c)
  have cg : Tendsto G (𝓝 p) (𝓝 U) := by
    have e := (f.sub g).const_smul ε⁻¹
    rw [eq,add_sub_cancel_left,inv_smul_smul₀ pos.ne'] at e
    exact e
  have cv : Tendsto (fun q => (a,c,ε,G q)) (𝓝 p) (𝓝 (a,c,ε,U)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds cg))
  filter_upwards [l,r,cv.eventually (op.mem_nhds mem)] with q h' k' w
  refine ⟨(a,c,ε,G q),w,h',k',pos,?_⟩
  change proj J K q a = proj J K q c + ε • G q
  rw [show G q = ε⁻¹ • _ from rfl,smul_inv_smul₀ pos.ne',add_sub_cancel]

theorem frozen (J : Camera) (K : Knot) : ∀ᶠ p in residual ℝ, Frozen J K p := by
  filter_upwards [Generic.approximate (R := finite J K) (finite_open J K)]
    with p h a c U ha hc e
  obtain ⟨v,u,w,ε,G,cv,cu,cw,ce,cg,hit⟩ := e
  have lim : Tendsto (fun n => (u n,w n,ε n,G n)) atTop (𝓝 (a,c,0,U)) :=
    cu.prodMk_nhds (cw.prodMk_nhds (ce.prodMk_nhds cg))
  have all := h.sequence cv lim (show ∀ᶠ n in atTop, finite J K (v n) (u n,w n,ε n,G n) from
    (ha.near cv cu).1.and ((hc.near cv cw).1.and hit))
  obtain ⟨s,cs,ok⟩ := exists_seq_forall_of_frequently all
  exact ⟨_,_,_,_,cs.fst_nhds,cs.snd_nhds.fst_nhds,cs.snd_nhds.snd_nhds.fst_nhds,
    cs.snd_nhds.snd_nhds.snd_nhds,Eventually.of_forall fun i => (ok i).2.2⟩

end
end Tame.Chord

end
