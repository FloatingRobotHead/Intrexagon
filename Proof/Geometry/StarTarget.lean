module

public import StarTower
public import Frontier

@[expose] public section
namespace WeakSakuma.StarGraph
open Set Function Topology Tower
noncomputable section
variable {V : Type} [Fintype V] {K : Tower.Complex V} {f : StandardDisk → ↥K.points}
    {a : ℝ} {n m : ℕ} (L : StarGraph K f a n)
    {B : Stage ↥L.block}

def labels (B : Stage ↥L.block) (x : B.X) : Finset V :=
  (finite_range fun i : {i // x ∈ L.piece B i} => L.v i.val).toFinset

theorem mem_labels {x : B.X} {v : V} :
    v ∈ L.labels B x ↔ ∃ i, x ∈ L.piece B i ∧ L.v i = v := by
  simp [labels]

theorem labels_nonempty (full : Full B) (x : B.X) : (L.labels B x).Nonempty := by
  obtain ⟨i,hi⟩ := L.piece_cover full x
  exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩⟩

theorem label_le (r : Projection L.stage B) (x : B.X) (v : V)
    (hv : v ∈ L.labels B x) : a ≤ (r.q x).val v := by
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have mem : r.q x ∈ L.patch i := by
    rw [← L.piece_target r i]
    exact ⟨x,hi,rfl⟩
  exact mem

theorem mem_target (x : B.X) (y : ↥K.points) :
    y ∈ L.localTarget B x ↔ ∃ v ∈ L.labels B x, a ≤ y.val v := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact ⟨L.v i.val,L.mem_labels.mpr ⟨i.val,i.property,rfl⟩,hi⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩

theorem target_interior (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x : B.X) (y : ↥K.points) :
    y ∈ interior (L.localTarget B x) ↔ ∃ i, x ∈ L.piece B i ∧ a < y.val (L.v i) := by
  classical
  constructor
  · intro hy
    by_contra! h
    obtain ⟨w,hw⟩ := large y
    have nz := (L.pos.trans hw).ne'
    let p : ↥K.points := ⟨_,K.vertex_mem y.property nz⟩
    have sub : SameFace y p := same_of_sub fun v hv =>
      ite_eq_right (fun e : v = w => nz (e ▸ hv))
    have cont : Continuous (line y p sub) :=
      continuous_line continuous_const continuous_const continuous_id (fun _ => sub)
    have cl : (0:I) ∈ closure (Ioi 0) :=
      mem_closure_iff_nhdsWithin_neBot.mpr (nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩)
    obtain ⟨t,ht,pt⟩ := mem_closure_iff.mp cl _ (isOpen_interior.preimage cont)
      (by rw [mem_preimage,line_zero]; exact hy)
    obtain ⟨i,hi⟩ := mem_iUnion.mp (interior_subset (show line y p sub t ∈
      interior (L.localTarget B x) from ht))
    have le := h i.val i.property
    have ne : L.v i.val ≠ w := fun e => hw.not_ge (e ▸ le)
    have z : p.val (L.v i.val) = 0 := if_neg ne
    change a ≤ (1-t.val) * y.val (L.v i.val) + t.val * p.val (L.v i.val) at hi
    rw [z,mul_zero,add_zero] at hi
    have hh := hi.trans (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr t.property.2))
    linarith [mul_pos (show 0 < t.val from pt) L.pos]
  rintro ⟨i,hx,hi⟩
  let U : Set ↥K.points := {p | a < p.val (L.v i)}
  have op : IsOpen U := isOpen_lt continuous_const
    ((continuous_apply (L.v i)).comp continuous_subtype_val)
  have sub : U ⊆ L.localTarget B x := fun p hp =>
    mem_iUnion.mpr ⟨⟨i,hx⟩,(show a < p.val (L.v i) from hp).le⟩
  exact interior_maximal sub op hi

theorem regular_iff (full : Full B) (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) ↔
    ∃ i, x ∈ L.piece B i ∧ a < (r.q x).val (L.v i) := by
  rw [← L.target_interior large x (r.q x)]
  refine ⟨?_,L.chart_strict full tr r x⟩
  rintro ⟨e,he,eq⟩
  rw [← L.incident_target r x,eq]
  exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp (L.incident_neighborhood full x)))

theorem labels_eq_of_irregular (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w) (x : B.X)
    (hx : ¬ ∃ e : OpenPartialHomeomorph B.X ↥K.points, x ∈ e.source ∧ r.q = e) :
    ∀ v ∈ L.labels B x, (r.q x).val v = a := by
  intro v hv
  refine le_antisymm (le_of_not_gt ?_) (L.label_le r x v hv)
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  exact fun h => hx ((L.regular_iff full tr r large x).mpr ⟨i,hi,h⟩)

theorem target_region (x : B.X) :
    L.localTarget B x = Frontier.region K (L.labels B x) a :=
  Set.ext (L.mem_target x)

theorem regular_nearby_iff (full : Full B)
    (tr : Tracks (coincidences (imageStage L.stage) L.cell) B)
    (r : Projection L.stage B) (large : ∀ y : ↥K.points, ∃ w, a < y.val w)
    (x p : B.X) (hp : p ∈ interior (L.incident B x)) :
    (∃ e : OpenPartialHomeomorph B.X ↥K.points, p ∈ e.source ∧ r.q = e) ↔
    0 < Frontier.height (L.labels B x) (L.labels_nonempty full x) a (r.q p).val := by
  rw [Frontier.height,Finset.lt_sup'_iff]
  constructor
  · rintro ⟨e,he,eq⟩
    have hh : r.q p ∈ interior (L.localTarget B x) := by
      rw [← L.incident_target r x,eq]
      exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds he (mem_interior_iff_mem_nhds.mp hp))
    obtain ⟨i,hi,h⟩ := (L.target_interior large x _).mp hh
    exact ⟨L.v i,L.mem_labels.mpr ⟨i,hi,rfl⟩,sub_pos.mpr h⟩
  rintro ⟨v,hv,h⟩
  obtain ⟨i,hi,rfl⟩ := L.mem_labels.mp hv
  have strict := sub_pos.mp h
  have mem : r.q p ∈ L.patch i := strict.le
  rw [← L.piece_target r i] at mem
  obtain ⟨q,hq,hqp⟩ := mem
  have hinc : q ∈ L.incident B x := mem_iUnion.mpr ⟨⟨i,hi⟩,hq⟩
  obtain rfl := L.inj_incident tr r x (interior_subset hp) hinc hqp.symm
  exact (L.regular_iff full tr r large _).mpr ⟨i,hq,strict⟩

end
end WeakSakuma.StarGraph
end
