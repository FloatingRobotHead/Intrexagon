module

public import PlanarOpen
public import LocalCrossing

@[expose] public section
namespace WeakSakuma
open Set Topology Function Tower
noncomputable section

def diskPlane : StandardDisk → ℝ × ℝ :=
  Complex.equivRealProdCLM.toHomeomorph ∘ Subtype.val

theorem diskPlane_emb : IsEmbedding diskPlane :=
  Complex.equivRealProdCLM.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

theorem inside_of_open {U : Set StandardDisk} (op : IsOpen (diskPlane '' U)) :
    IsOpen U ∧ ∀ s, diskBoundary s ∉ U := by
  let h := Complex.equivRealProdCLM.toHomeomorph
  have og : IsOpen (h '' (Subtype.val '' U)) := by rw [← image_comp]; exact op
  have ov : IsOpen (Subtype.val '' (U)) := by
    simpa only [preimage_image_eq _ h.injective] using og.preimage h.continuous
  constructor
  · simpa only [preimage_image_eq _ Subtype.val_injective] using
      ov.preimage (show Continuous (Subtype.val : StandardDisk → ℂ) from continuous_subtype_val)
  intro s hs
  have sub : Subtype.val '' (U) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hs' := interior_maximal sub ov (mem_image_of_mem Subtype.val hs)
  rw [interior_closedBall',Metric.mem_ball,dist_zero_right,diskBoundary,diskPoint_norm] at hs'
  simp at hs'

theorem embedded_disk_inside {E : StandardDisk → StandardDisk} (e : IsEmbedding E) :
    IsOpen (range E \ range (E ∘ diskBoundary)) ∧
      ∀ s, diskBoundary s ∉ range E \ range (E ∘ diskBoundary) := by
  let B := {x : StandardDisk | ‖x.val‖ < 1}
  have eq : range E \ range (E ∘ diskBoundary) = E '' B := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z,rfl⟩,hz⟩
      rcases disk_cases z with ⟨s,rfl⟩ | h
      · exact (hz ⟨s,rfl⟩).elim
      exact ⟨z,h,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      refine ⟨⟨z,rfl⟩,?_⟩
      rintro ⟨s,hs⟩
      exact no_edge hz s (e.injective hs)
  rw [eq]
  apply inside_of_open
  rw [← image_comp]
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have o : IsOpen B := isOpen_lt continuous_subtype_val.norm continuous_const
  exact plane_image (o.mem_nhds hz) hz (diskPlane_emb.continuous.comp e.continuous)
    (diskPlane_emb.injective.comp e.injective).injOn

namespace OneBand

def attach {γ : T → StandardDisk} (band : T × I → StandardDisk)
    (emb : IsEmbedding band) (center : range (fun s => band (s,halfLevel)) = range γ)
    (cap : StandardDisk → StandardDisk) (disk : IsEmbedding cap)
    (seam : range (fun s => band (s,1)) = range (cap ∘ diskBoundary))
    (clean : ∀ z, ‖z.val‖ < 1 → cap z ∉ range band)
    (outer : ∀ s, diskBoundary s ∉ range (fun t => band (t,0))) : OneBand γ := by
  have inside : IsOpen ((range band ∪ range cap) \ range (fun s => band (s,0))) ∧
      ∀ s, diskBoundary s ∉ range band ∪ range cap := by
    obtain ⟨E,e,bd,im⟩ := splice_cap emb disk seam clean
    have h := embedded_disk_inside e.isEmbedding
    rw [im,show E ∘ diskBoundary = fun s => band (s,0) from funext bd] at h
    exact ⟨h.1,fun s hs => h.2 s ⟨hs,outer s⟩⟩
  exact ⟨band,emb,center,cap,disk,seam,clean,inside.1,inside.2⟩

end OneBand
end
end WeakSakuma
