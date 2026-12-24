module
public import Mesh
public import StarCells
public import Walk
public import FrontierCharts
public import ExteriorBoundary
public import Incidence
public import Ambient
public import LocalCrossing

@[expose] public section
namespace WeakSakuma.Presentation.Rise
open Set Topology Function Filter Radial
noncomputable section

variable {F : Domain → R3} {m : ℤ} {f : StandardDisk → R3}
  {R : ℝ} {P : Presentation F R} (H : P.Rise f)

theorem connected_mark (h : ProperMap F m f) (em : IsClosedEmbedding (slope F m))
    {S : Set H.B.X} (conn : IsPreconnected S) (meets : (S ∩ range H.curve).Nonempty)
    (maps : MapsTo (P.e ∘ H.r.q) S (range (slope F m))) : S ⊆ range H.curve := by
  let q := P.e ∘ H.r.q
  have rim (t) : q (H.curve t) = slope F m t := (H.down_disk _).trans (h.boundary t)
  choose g hg using fun x : S => maps x.property
  have eq : slope F m ∘ g = q ∘ Subtype.val := funext hg
  have cg : Continuous g := em.isEmbedding.continuous_iff.mpr
    (eq.symm ▸ (P.emb.continuous.comp H.r.cont).comp continuous_subtype_val)
  obtain ⟨_,hx,t,rfl⟩ := meets
  let x : S := ⟨H.curve t,hx⟩
  have atx : g x = t := em.injective ((hg x).trans (rim t))
  let _ := isPreconnected_iff_preconnectedSpace.mp conn
  have inj := (H.L.locally_injective H.last.full H.last.tracks H.r).comp_left P.emb.injective
  have same : H.curve ∘ g = Subtype.val :=
    (T2Space.isSeparatedMap q).eq_of_comp_eq inj ((H.embedded h em).continuous.comp cg)
      continuous_subtype_val (funext fun y => (rim (g y)).trans (hg y)) x (congrArg H.curve atx)
  exact fun y hy => ⟨g ⟨y,hy⟩,congrFun same ⟨y,hy⟩⟩

end
end WeakSakuma.Presentation.Rise
end
