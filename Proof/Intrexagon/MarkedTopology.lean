module

public import Intrexagon.Made

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.PL
open Set Metric Topology Filter Function
noncomputable section

scoped instance homeomorphTopology {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (X ≃ₜ Y) :=
  TopologicalSpace.induced (fun h : X ≃ₜ Y =>
    ((⟨h,h.continuous⟩ : C(X,Y)),(⟨h.symm,h.symm.continuous⟩ : C(Y,X)))) inferInstance

variable {U V W : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
  {f : U ≃ₜ V} {g : V ≃ₜ W} {ι : Type*} {l : Filter ι} {F : ι → U ≃ₜ V} {G : ι → V ≃ₜ W}

theorem pair_inducing : IsInducing (@pair U V _ _) := ⟨rfl⟩

theorem pair_conv : Tendsto F l (𝓝 f) ↔ Tendsto (fun n => pair (F n)) l (𝓝 (pair f)) :=
  pair_inducing.tendsto_nhds_iff

theorem hsymm (h : Tendsto F l (𝓝 f)) : Tendsto (fun i => (F i).symm) l (𝓝 f.symm) :=
  pair_conv.mpr ((pair_conv.mp h).snd_nhds.prodMk_nhds (pair_conv.mp h).fst_nhds)

theorem hcomp [LocallyCompactSpace V] (h : Tendsto F l (𝓝 f)) (k : Tendsto G l (𝓝 g)) :
    Tendsto (fun i => (F i).trans (G i)) l (𝓝 (f.trans g)) := by
  have a := pair_conv.mp h
  have b := pair_conv.mp k
  exact pair_conv.mpr ((b.fst_nhds.compCM a.fst_nhds).prodMk_nhds
    (a.snd_nhds.compCM b.snd_nhds))

theorem hconst (g : U ≃ₜ V) : Tendsto (fun _ : ι => g) l (𝓝 g) := tendsto_const_nhds

theorem hclose (h : Tendsto F l (𝓝 f)) {K : Set U} (k : IsCompact K) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, dist (f x) (F i x) < ε :=
  Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (pair_conv.mp h).fst_nhds K k) _ e

theorem hmaps (h : Tendsto F l (𝓝 f)) {K : Set U} (k : IsCompact K) {D : Set V}
    (op : IsOpen D) (sub : MapsTo f K D) : ∀ᶠ i in l, MapsTo (F i) K D := by
  exact (pair_conv.mp h).fst_nhds.eventually (ContinuousMap.eventually_mapsTo k op sub)

end
end Tame.PL

end
