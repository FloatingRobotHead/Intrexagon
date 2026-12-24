module

public import GlobalVisit
public import ShortArcs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Ray.Box
open Set Topology Filter

def SectionInterval (K : Knot) (P I : Set Space) : Prop :=
  ∃ t : ℝ, K.curve t ∈ P ∧ I = K.curve '' connectedComponentIn (K.curve ⁻¹' P) t ∧
    I = connectedComponentIn (range K.curve ∩ P) (K.curve t) ∧ ¬ I.Subsingleton

namespace SectionInterval
variable {K : Knot} {P J : Set Space}

theorem subset (sj : SectionInterval K P J) : J ⊆ range K.curve ∩ P := by
  obtain ⟨_,_,_,eq,_⟩ := sj
  rw [eq]
  exact connectedComponentIn_subset _ _

theorem on_plane (sj : SectionInterval K P J) {X : Space} (h : X ∈ J) : X ∈ P :=
  (sj.subset h).2

theorem isClosed (sj : SectionInterval K P J) (hp : IsClosed P) : IsClosed J := by
  obtain ⟨_,m,_,eq,_⟩ := sj
  rw [eq]
  exact Slide.closed_component ((knot_compact K).isClosed.inter hp) ⟨mem_range_self _,m⟩

theorem join (sj : SectionInterval K P J) {x : Space} (hz : x ∈ J) :
    J = connectedComponentIn (range K.curve ∩ P) x := by
  obtain ⟨_,_,_,eq,_⟩ := sj
  rw [eq] at hz
  exact eq.trans (connectedComponentIn_eq hz)

theorem inside (sj : SectionInterval K P J) {z s : ℝ} (hz : K.curve z ∈ J)
    (arc : ∀ u ∈ uIcc z s, K.curve u ∈ P) : ∀ u ∈ uIcc z s, K.curve u ∈ J := by
  rw [sj.join hz]
  have pc := isPreconnected_uIcc.image K.curve
    (K.continuous.continuousOn (s := uIcc z s))
  have sub : K.curve '' uIcc z s ⊆ range K.curve ∩ P := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨mem_range_self _,arc u hu⟩
  exact fun _ hu => pc.subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc)
    sub (mem_image_of_mem _ hu)

theorem near {t : ℝ} (hi : SectionInterval K P J) (hit : K.curve t ∈ J)
    (h : t ∈ interior (K.curve ⁻¹' P)) : ∀ᶠ e in 𝓝 t, K.curve e ∈ J := by
  obtain ⟨a,b,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp h)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with e he
  exact hi.inside hit (s := e)
    (fun _ h => sub (ordConnected_Ioo.uIcc_subset ht he h)) _ right_mem_uIcc

end SectionInterval

theorem gap_unit {τ w : ℝ} (hw : 0 < w) (hs : w < 1/2) (x : FrameBase τ) (i : Bool) :
    gap w x i ∈ Icc (0:ℝ) 1 := by
  have g := gap_mem hs x i
  exact ⟨hw.le.trans g.1,g.2.trans (sub_le_self _ hw.le)⟩

end Tame.Ray.Box

end
