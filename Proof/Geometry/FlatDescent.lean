module
public import BlendGerm
public import FlatDisk
public import FieldExist
public import ProjectedGerm
public import ThinBand
public import PatchAvoid
public import SetBoundary
public import FlatTriangles
public import FlatSpan

@[expose] public section
namespace WeakSakuma
open Set Topology Tower Function Position Radial
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : ConnectedCover X}
  {a : T → X} {U : Set X} {q : X → R3} {D E : Upstairs p a U}

namespace Position
theorem Mesh.descend_flat (M : Mesh q D) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U) :
    FlatSpan q a U := by
  obtain ⟨E,protect,v,gen,lin⟩ := M.position two cq loc home op
  obtain ⟨u,inj⟩ := disk_orientation M.coord
  have data := Mesh.collision_data inj protect loc gen lin
  have t := AtMostTwo.proj two E.emb.injective
  obtain ⟨a,b,seg⟩ := data.pieces_exist
  let R : Decomposition M.K v M.W (doubleCoords M.coord E.shadow) := ⟨data,a,b,seg⟩
  obtain ⟨G,field⟩ := R.field_exists inj
  obtain ⟨L,inst,γ,η,pair,sep,locus⟩ := R.capped inj field protect t
  refine flat_resolve pair sep locus ?_ E.continuous E.edge E.inside
    (affine_planes v M.coord lin fun z => M.dim _ (M.coord z).property)
  intro i
  obtain ⟨g,flat⟩ := field.flat_germ inj lin (pair i)
  exact g.flat_local flat home op loc E.continuous t (pair i)

end Position

theorem flat_step (D : Upstairs p a U) (two : p.Two) (cq : Continuous q)
    (loc : IsLocallyInjective q) (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (ia : Injective a) (out : ∀ s, a s ∉ U) (lines : FlatCover (range (q ∘ a)) 1)
    (planes : FlatCover (range (q ∘ D.shadow)) 2) : FlatSpan q a U := by
  have edge : (q ∘ D.shadow) ∘ diskBoundary = q ∘ a := funext fun s => congrArg q (D.edge s)
  obtain ⟨T⟩ := Position.flat_disk (cq.comp D.continuous) (local_comp D.continuous D.locally loc)
    planes (by rw [edge]; exact lines)
  obtain ⟨M⟩ := TriangleMap.mesh (q:=q) (D:=D) T two ia out
  exact M.descend_flat two cq loc home op

end
end WeakSakuma
end
