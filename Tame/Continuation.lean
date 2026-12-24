module

public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Continuation

open Set Function Topology

variable {X : Type*} [TopologicalSpace X] {L : Type*} {ι : Type*}

theorem clopen_between [T2Space X] [CompactSpace X] (x : X) {U : Set X}
    (ho : IsOpen U) (hs : connectedComponent x ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U := by
  rw [connectedComponent_eq_iInter_isClopen] at hs
  let F := { s : Set X // IsClopen s ∧ x ∈ s }
  have e := disjoint_compl_left_iff_subset.mpr hs
  obtain ⟨s, h⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun p : F => p.val) (fun p => p.property.1.isClosed) e
  refine ⟨⋂ p ∈ s, p.val, isClopen_biInter_finset (fun p _ => p.property.1),
    mem_iInter₂.mpr (fun p _ => p.property.2), ?_⟩
  exact disjoint_compl_left_iff_subset.mp h

theorem component_leaves_open [T2Space X] {S C U : Set X}
    (cs : IsCompact S) (conn : IsConnected S) (hc : IsClosed C)
    (hu : IsOpen U) (inc : S ∩ U ⊆ C)
    {x z : X} (hx : x ∈ S) (xc : x ∈ C) (hz : z ∈ S) (out : z ∉ C) :
    ∃ A ⊆ S ∩ C, IsCompact A ∧ IsConnected A ∧ x ∈ A ∧ ∃ y ∈ A, y ∉ U := by
  let B := S ∩ C
  let p : B := ⟨x,hx,xc⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp (cs.inter_right hc)
  refine ⟨Subtype.val '' connectedComponent p,?_,
    isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
    mem_image_of_mem _ mem_connectedComponent,?_⟩
  · rintro _ ⟨t,_,rfl⟩
    exact t.property
  by_contra! h
  obtain ⟨V,hv,vp,sub⟩ := clopen_between p (hu.preimage continuous_subtype_val)
    (fun y hy => h y.val (mem_image_of_mem _ hy))
  obtain ⟨W,hw,eq⟩ := isOpen_induced_iff.mp hv.isOpen
  have cw : IsClosed ((Subtype.val : B → X) '' V) :=
    (hv.isClosed.isCompact.image continuous_subtype_val).isClosed
  have inside : (Subtype.val : B → X) '' V ⊆ U ∩ W := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨sub ht,show t ∈ (Subtype.val : B → X) ⁻¹' W from eq.symm ▸ ht⟩
  have cover : S ⊆ U ∩ W ∪ ((Subtype.val : B → X) '' V)ᶜ :=
    fun _ _ => or_iff_not_imp_right.mpr fun e => inside (not_not.mp e)
  have ext : z ∉ (Subtype.val : B → X) '' V := by
    rintro ⟨y,_,rfl⟩
    exact out y.property.2
  obtain ⟨y,hy,⟨yu,yw⟩,avoid⟩ := conn.2 _ _ (hu.inter hw) cw.isOpen_compl cover
    ⟨x,hx,inside (mem_image_of_mem _ vp)⟩ ⟨z,hz,ext⟩
  exact avoid ⟨⟨y,hy,inc ⟨hy,yu⟩⟩,by rw [← eq]; exact yw,rfl⟩

theorem one_closed_piece [T2Space X] [Countable ι] {S : Set X}
    (hcomp : IsCompact S) (hconn : IsConnected S)
    (F : ι → Set X) (closed : ∀ i, IsClosed (F i))
    (unique : ∀ x ∈ S, ∀ i j, x ∈ F i → x ∈ F j → i = j)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ F i) : ∃ i, S ⊆ F i := by
  classical
  by_contra fail
  have hv : ∀ i, ¬ S ⊆ F i := not_exists.mp fail
  let P := {T : Set X // T ⊆ S ∧ IsCompact T ∧ IsConnected T ∧ ∀ i, ¬ T ⊆ F i}
  have step (T : P) (i : ι) : ∃ R : P, R.val ⊆ T.val ∧ Disjoint R.val (F i) := by
    obtain ⟨sub,ct,conn,many⟩ := T.property
    by_cases d : Disjoint T.val (F i)
    · exact ⟨T,Subset.rfl,d⟩
    obtain ⟨x,hx,xi⟩ := not_disjoint_iff.mp d
    obtain ⟨y,hy,out⟩ := not_subset.mp (many i)
    obtain ⟨j,yj⟩ := hcover y (sub hy)
    have dis : Disjoint (T.val ∩ F j) (T.val ∩ F i) :=
      disjoint_left.mpr fun z a b => out ((unique z (sub a.1) j i a.2 b.2) ▸ yj)
    obtain ⟨U,V,op,ov,hu,hv,sep⟩ := SeparatedNhds.of_isCompact_isCompact
      (ct.inter_right (closed j)) (ct.inter_right (closed i)) dis
    have uc : U ⊆ Vᶜ := fun _ m => disjoint_left.mp sep m
    obtain ⟨R,inc,cr,con,yr,q,hq,nq⟩ := component_leaves_open ct conn ov.isClosed_compl op
      (inter_subset_right.trans uc) hy (uc (hu ⟨hy,yj⟩)) hx (fun h => h (hv ⟨hx,xi⟩))
    refine ⟨⟨R,(inc.trans inter_subset_left).trans sub,cr,con,?_⟩,inc.trans inter_subset_left,?_⟩
    · intro k all
      have e : j = k := unique y (sub hy) j k yj (all yr)
      subst k
      exact nq (hu ⟨(inc hq).1,all hq⟩)
    exact disjoint_left.mpr fun _ m h => (inc m).2 (hv ⟨(inc m).1,h⟩)
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨i, _⟩ := hcover x hx
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let C : ℕ → P := Nat.rec ⟨S, Subset.rfl, hcomp, hconn, hv⟩
    (fun n T => (step T (e n)).choose)
  have hC (n : ℕ) : (C (n+1)).val ⊆ (C n).val ∧ Disjoint (C (n+1)).val (F (e n)) :=
    (step (C n) (e n)).choose_spec
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (C n).val) (fun n => (hC n).1) (fun n => (C n).property.2.2.1.nonempty)
    hcomp (fun n => (C n).property.2.1.isClosed)
  obtain ⟨j, hj⟩ := hcover y ((C 0).property.1 (mem_iInter.mp hy 0))
  obtain ⟨n, rfl⟩ := he j
  exact disjoint_left.mp (hC n).2 (mem_iInter.mp hy (n+1)) hj

theorem separate_closed [NormalSpace X] [Finite ι] {A : ι → Set X}
    (c : ∀ i, IsClosed (A i)) (d : Pairwise (Disjoint on A)) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i) ∧ A i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  have nh : Pairwise (Disjoint on (fun i => 𝓝ˢ (A i))) :=
      fun i j h => disjoint_nhdsSet_nhdsSet (c i) (c j) (d h)
  exact nh.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (A i))

theorem disjoint_refinement [Countable ι] (V : ι → Set X) (v : ∀ i, IsClopen (V i)) :
    ∃ W : ι → Set X, (∀ i, IsClopen (W i) ∧ W i ⊆ V i) ∧
      Pairwise (Disjoint on W) ∧ (⋃ i, V i) ⊆ ⋃ i, W i := by
  classical
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat ι
  let T (i : ι) := k ⁻¹' Iio (k i)
  let W (i : ι) := V i \ ⋃ j ∈ T i, V j
  have mem {i : ι} {x : X} (h : x ∈ W i) : ∀ j, x ∈ V j → k i ≤ k j :=
    fun j m => le_of_not_gt fun e => h.2 (mem_iUnion₂.mpr ⟨j,e,m⟩)
  refine ⟨W,?_,?_,?_⟩
  · intro i
    have fin : (T i).Finite := (finite_Iio (k i)).preimage hk.injOn
    exact ⟨(v i).diff (fin.isClopen_biUnion fun j _ => v j),sdiff_subset⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ a b => ne (hk (le_antisymm (mem a _ b.1) (mem b _ a.1)))
  intro x hx
  obtain ⟨i,m⟩ := mem_iUnion.mp hx
  have exists' : ∃ n, ∃ j, x ∈ V j ∧ k j = n := ⟨_,i,m,rfl⟩
  obtain ⟨j,mj,e⟩ := Nat.find_spec exists'
  refine mem_iUnion.mpr ⟨j,mj,?_⟩
  intro a
  obtain ⟨l,lt,ml⟩ := mem_iUnion₂.mp a
  exact (show k l < k j from lt).not_ge (e.trans_le (Nat.find_min' exists' ⟨l,ml,rfl⟩))

theorem clopen_pieces {P : Set X} (hP : IsLindelof P)
    {V : ι → Set X} (cl : ∀ i, IsClopen (V i)) (cover : P ⊆ ⋃ i, V i) :
    ∃ S : Set ι, S.Countable ∧ ∃ W : S → Set X,
      (∀ i : S, IsClopen (W i) ∧ W i ⊆ V i.val) ∧
      Pairwise (Disjoint on W) ∧ P ⊆ ⋃ i, W i := by
  obtain ⟨S,ct,sub⟩ := hP.elim_countable_subcover V (fun i => (cl i).isOpen) cover
  let _ := ct.to_subtype
  obtain ⟨W,w,d,b⟩ := disjoint_refinement (fun i : S => V i.val) (fun _ => cl _)
  exact ⟨S,ct,W,w,d,sub.trans (by rwa [iUnion_subtype] at b)⟩

theorem clopen_choice [LindelofSpace X] {U : ι → Set X}
    (h : ∀ x, ∃ i V, IsClopen V ∧ x ∈ V ∧ V ⊆ U i) :
    ∃ tag : X → ι, IsLocallyConstant tag ∧ ∀ x, x ∈ U (tag x) := by
  choose i V cv hit sub using h
  obtain ⟨S,_,W,w,d,b⟩ := clopen_pieces isLindelof_univ cv
    (fun x _ => mem_iUnion.mpr ⟨x,hit x⟩)
  choose j hj using fun x => mem_iUnion.mp (b (mem_univ x))
  refine ⟨fun x => i (j x).val,(IsLocallyConstant.iff_eventually_eq _).mpr ?_,
    fun x => sub _ ((w _).2 (hj x))⟩
  intro x
  filter_upwards [(w (j x)).1.isOpen.mem_nhds (hj x)] with y hy
  have z : j y = j x := by_contra fun n => disjoint_left.mp (d n) (hj y) hy
  rw [z]

def Unavoidable (T : ι → Set X) : Prop :=
  ∀ tag : X → ι, IsLocallyConstant tag → ∃ x, x ∈ T (tag x)

theorem Unavoidable.component [T2Space X] [CompactSpace X]
    {T : ι → Set X} (h : Unavoidable T) (hc : ∀ i, IsClosed (T i)) :
    ∃ x, ∀ i, ∃ y ∈ connectedComponent x, y ∈ T i := by
  by_contra! hn
  obtain ⟨tag,lc,miss⟩ := clopen_choice (U := fun i => (T i)ᶜ) (by
    intro x
    obtain ⟨i,hi⟩ := hn x
    exact ⟨i,clopen_between x (hc i).isOpen_compl (fun y hy => hi y hy)⟩)
  obtain ⟨x,hx⟩ := h tag lc
  exact miss x hx

end Tame.Continuation

end
