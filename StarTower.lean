module

public import StarGraph
public import WeakSakuma

@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)

def cell (i : Fin n) : Set ↥L.block := Subtype.val ⁻¹' (L.S i ×ˢ L.patch i)

theorem cell_cover (x : L.block) : ∃ i, x ∈ L.cell i :=
  by obtain ⟨i,hi⟩ := mem_iUnion.mp x.property; exact ⟨i,hi⟩

theorem cell_compact (i) : IsCompact (L.cell i) := by
  letI : CompactSpace ↥L.block := isCompact_iff_compactSpace.mp L.compact
  exact (((L.compactS i).prod (L.compactPatch i)).isClosed.preimage continuous_subtype_val).isCompact

theorem cell_target (i) : L.stage.f '' L.cell i = L.patch i := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  obtain ⟨w,hw⟩ := L.nonempty i
  intro hy
  exact ⟨⟨(w,y),mem_iUnion.mpr ⟨i,hw,hy⟩⟩,⟨hw,hy⟩,rfl⟩

theorem cell_coincidences (hc : ∀ i j, IsPreconnected (L.patch i ∩ L.patch j))
    (k : Fin n × Fin n) :
    IsPreconnected (coincidences (imageStage L.stage) L.cell k) := by
  obtain ⟨i,j⟩ := k
  let W := (L.S i ×ˢ L.S j) ×ˢ (L.patch i ∩ L.patch j)
  letI : PreconnectedSpace ↥W := isPreconnected_iff_preconnectedSpace.mp
    (((L.convexS i).isPreconnected.prod (L.convexS j).isPreconnected).prod (hc i j))
  let b (p : W) : ↥L.block × ↥L.block :=
    (⟨(p.val.1.1,p.val.2),mem_iUnion.mpr ⟨i,p.property.1.1,p.property.2.1⟩⟩,
     ⟨(p.val.1.2,p.val.2),mem_iUnion.mpr ⟨j,p.property.1.2,p.property.2.2⟩⟩)
  have cb : Continuous b :=
    ((continuous_subtype_val.fst.fst.prodMk continuous_subtype_val.snd).subtype_mk _).prodMk
      ((continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _)
  have eq : coincidences (imageStage L.stage) L.cell (i,j) = range b := by
    ext p
    obtain ⟨⟨⟨x,y⟩,hxy⟩,⟨⟨z,v⟩,hzv⟩⟩ := p
    constructor
    · rintro ⟨hx,hz,eq⟩
      have same : y = v := congrArg Subtype.val eq
      subst v
      exact ⟨⟨((x,z),y),⟨hx.1,hz.1⟩,hx.2,hz.2⟩,rfl⟩
    · rintro ⟨q,hq⟩
      rw [← hq]
      exact ⟨⟨q.property.1.1,q.property.2.1⟩,⟨q.property.1.2,q.property.2.2⟩,rfl⟩
  rw [eq]
  exact isPreconnected_range cb

variable {B : Stage ↥L.block}

def piece (B : Stage ↥L.block) (i : Fin n) : Set B.X := B.f '' L.cell i

theorem piece_compact (B : Stage ↥L.block) (i) : IsCompact (L.piece B i) :=
  (L.cell_compact i).image B.cf

theorem piece_target (r : Projection L.stage B) (i) :
    r.q '' L.piece B i = L.patch i := by
  unfold piece
  rw [image_image]
  exact (congrArg (fun g => g '' L.cell i) (funext r.proj)).trans (L.cell_target i)

theorem piece_cover (full : Full B) (x : B.X) : ∃ i, x ∈ L.piece B i := by
  obtain ⟨p,rfl⟩ := full x
  obtain ⟨i,h⟩ := L.cell_cover p
  exact ⟨i,p,h,rfl⟩

def incident (B : Stage ↥L.block) (x : B.X) : Set B.X :=
  ⋃ i : {i // x ∈ L.piece B i}, L.piece B i.val

def localTarget (B : Stage ↥L.block) (x : B.X) : Set ↥K.points :=
  ⋃ i : {i // x ∈ L.piece B i}, L.patch i.val

theorem incident_compact (B : Stage ↥L.block) (x : B.X) : IsCompact (L.incident B x) :=
  isCompact_iUnion fun i => L.piece_compact B i.val

theorem incident_target (r : Projection L.stage B) (x : B.X) :
    r.q '' L.incident B x = L.localTarget B x := by
  unfold incident localTarget
  rw [image_iUnion]
  exact congrArg (fun u => ⋃ i : {i // x ∈ L.piece B i}, u (i.val)) (funext (L.piece_target r))

theorem incident_neighborhood (full : Full B) (x : B.X) : x ∈ interior (L.incident B x) := by
  let C := ⋃ i : {i // x ∉ L.piece B i}, L.piece B i.val
  have cl : IsClosed C := isClosed_iUnion_of_finite fun i => (L.piece_compact B i.val).isClosed
  have sub : Cᶜ ⊆ L.incident B x := by
    intro y hy
    obtain ⟨i,hi⟩ := L.piece_cover full y
    by_cases h : x ∈ L.piece B i
    · exact mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
    exact False.elim (hy (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))
  apply interior_maximal sub cl.isOpen_compl
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact i.property hi

theorem coincide_of_meet (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) {i j : Fin n} (meet : (L.piece B i ∩ L.piece B j).Nonempty)
    {p q : B.X} (hp : p ∈ L.piece B i) (hq : q ∈ L.piece B j)
    (eq : r.q p = r.q q) : p = q := by
  obtain ⟨z,⟨x,hx,xz⟩,⟨y,hy,yz⟩⟩ := meet
  have h := xz.trans yz.symm
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  rw [r.proj,r.proj] at eq
  exact tr.whole (i,j) ⟨(x,y),⟨hx,hy,Subtype.ext (r.down h)⟩,h⟩
    (a,b) ⟨ha,hb,Subtype.ext eq⟩

theorem inj_incident (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) : InjOn r.q (L.incident B x) := by
  intro p hp q hq eq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  exact L.coincide_of_meet tr r (i := i.val) (j := j.val)
    ⟨x,i.property,j.property⟩ hi hj eq

theorem chart (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) :
    ∃ e : ↥(L.incident B x) ≃ₜ ↥(L.localTarget B x), ∀ y, (e y).val = r.q y.val := by
  letI : CompactSpace ↥(L.incident B x) := isCompact_iff_compactSpace.mp (L.incident_compact B x)
  have maps : MapsTo r.q (L.incident B x) (L.localTarget B x) := by
    intro y hy
    rw [← L.incident_target r x]
    exact ⟨y,hy,rfl⟩
  let q := maps.restrict _ _ _
  have bij : Bijective q := by
    constructor
    · exact fun p q e => Subtype.ext
        (L.inj_incident tr r x p.property q.property (congrArg Subtype.val e))
    intro y
    obtain ⟨y,mem⟩ := y
    rw [← L.incident_target r x] at mem
    obtain ⟨p,hp,eq⟩ := mem
    exact ⟨⟨p,hp⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective q bij
  have ce : Continuous e := r.cont.restrict maps
  exact ⟨ce.homeoOfEquivCompactToT2,fun _ => rfl⟩

theorem target_open_at_graph (B : Stage ↥L.block) (z : StandardDisk) :
    f z ∈ interior (L.localTarget B (B.f (L.graph z))) := by
  obtain ⟨i,hi⟩ := L.cover z
  let U : Set ↥K.points := {y | a < y.val (L.v i)}
  have op : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply (L.v i)).comp continuous_subtype_val)
  have mem : B.f (L.graph z) ∈ L.piece B i :=
    ⟨L.graph z,⟨hi,(L.inside z i hi).le⟩,rfl⟩
  have sub : U ⊆ L.localTarget B (B.f (L.graph z)) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨i,mem⟩,(show a < y.val (L.v i) from hy).le⟩
  exact interior_maximal sub op (L.inside z i hi)

theorem chart_strict (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (x : B.X) (hx : r.q x ∈ interior (L.localTarget B x)) :
    ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e := by
  obtain ⟨e,proj⟩ := L.chart tr r x
  let s : ↥(L.localTarget B x) → B.X := fun y => (e.symm y).val
  have cs : Continuous s := e.symm.continuous.subtype_val
  have sec (y) : r.q (s y) = y.val :=
    (proj (e.symm y)).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
  have li : IsLocallyInjective r.q := fun z => ⟨interior _,isOpen_interior,
    L.incident_neighborhood full z,(L.inj_incident tr r z).mono interior_subset⟩
  let b : ↥(L.incident B x) := ⟨x,interior_subset (L.incident_neighborhood full x)⟩
  have hy : (e b).val ∈ interior (L.localTarget B x) := by rw [proj]; exact hx
  obtain ⟨u,mem,eq⟩ := chart_at_section r.cont li cs sec (e b) hy
  have same : s (e b) = x := congrArg Subtype.val (e.symm_apply_apply b)
  rw [same] at mem
  exact ⟨u,mem,eq⟩

theorem graph_charts (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) : IsLocalHomeomorphOn r.q (range (B.f ∘ L.graph)) := by
  rintro _ ⟨z,rfl⟩
  apply L.chart_strict full tr r
  rw [Function.comp_apply,r.proj]
  exact L.target_open_at_graph B z

structure Last (B : Stage ↥L.block) : Prop where
  full : Full B
  terminal : ∀ p : ConnectedCover B.X, ¬ p.Two
  tracks : Tracks (coincidences (imageStage L.stage) L.cell) B

theorem locally_injective (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B) (r : Projection L.stage B) :
    IsLocallyInjective r.q :=
  fun x => ⟨interior (L.incident B x),isOpen_interior,L.incident_neighborhood full x,
    (L.inj_incident tr r x).mono interior_subset⟩

variable {L}

theorem Last.connected (h : L.Last B) (cf : Continuous f) :
    ConnectedSpace B.X := by
  letI := L.contractible cf
  exact Function.Surjective.connectedSpace h.full B.cf

end
end WeakSakuma.StarGraph
end
