module
public import Statement

@[expose] public section
namespace WeakSakuma.Terminal
open Set Function
noncomputable section
variable {X V : Type}

abbrev Overlap (U : V → Set X) (n : ℕ) :=
  {s : Finset V // s.card = n ∧ ∃ x, ∀ v ∈ s, x ∈ U v}

namespace Overlap
variable {U : V → Set X} {n m : ℕ} [DecidableEq V]

private theorem edge (E : Fin m ≃ Overlap U 2) {u v : V} (ne : u ≠ v)
    (meet : (U u ∩ U v).Nonempty) : ∃ a, (E a).val = {u,v} := by
  obtain ⟨x,hu,hv⟩ := meet
  let t : Overlap U 2 := ⟨{u,v},Finset.card_pair ne,x,by
    simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro hu hv⟩
  exact ⟨E.symm t,congrArg Subtype.val (E.apply_symm_apply t)⟩

private theorem edges (E : Fin m ≃ Overlap U 2) {u v w : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    ∃ a b c, (E a).val = {u,v} ∧ (E b).val = {v,w} ∧ (E c).val = {w,u} := by
  obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
  obtain ⟨a,ha⟩ := edge E uv ⟨x,hu,hv⟩
  obtain ⟨b,hb⟩ := edge E vw ⟨x,hv,hw⟩
  obtain ⟨c,hc⟩ := edge E uw.symm ⟨x,hw,hu⟩
  exact ⟨a,b,c,ha,hb,hc⟩

private theorem face (T : Fin n ≃ Overlap U 3) {u v w : V}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (meet : (U u ∩ U v ∩ U w).Nonempty) :
    ∃ t, (T t).val = {u,v,w} := by
  obtain ⟨x,⟨hu,hv⟩,hw⟩ := meet
  let s : Overlap U 3 := ⟨{u,v,w},Finset.card_eq_three.mpr ⟨u,v,w,uv,uw,vw,rfl⟩,x,by
    simpa only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] using And.intro hu (And.intro hv hw)⟩
  exact ⟨T.symm s,congrArg Subtype.val (T.apply_symm_apply s)⟩

private theorem sides (E : Fin m ≃ Overlap U 2) {u v w : V} {a b c : Fin m}
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (ha : (E a).val = {u,v}) (hb : (E b).val = {v,w}) (hc : (E c).val = {w,u}) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ d, d = a ∨ d = b ∨ d = c ↔ (E d).val ⊆ ({u,v,w} : Finset V) := by
  have ab : a ≠ b := by
    rintro rfl
    have h : u ∈ (E a).val := by simp [ha]
    simp [hb,uv,uw] at h
  have ac : a ≠ c := by
    rintro rfl
    have h : v ∈ (E a).val := by simp [ha]
    simp [hc,uv.symm,vw] at h
  have bc : b ≠ c := by
    rintro rfl
    have h : v ∈ (E b).val := by simp [hb]
    simp [hc,uv.symm,vw] at h
  have pair : Finset.powersetCard 2 ({v,w} : Finset V) = {{v,w}} := by
    simpa only [Finset.card_pair vw] using Finset.powersetCard_self ({v,w} : Finset V)
  have all : ({u,v,w} : Finset V).powersetCard 2 = {{u,v},{v,w},{w,u}} := by
    rw [Finset.powersetCard_succ_insert (by simp [uv,uw]) 1,pair,Finset.powersetCard_one]
    simp [Finset.pair_comm u w]
  refine ⟨ab,ac,bc,fun d => ?_⟩
  have h : (E d).val ∈ ({u,v,w} : Finset V).powersetCard 2 ↔ (E d).val ⊆ {u,v,w} :=
    Finset.mem_powersetCard.trans (and_iff_left (E d).property.1)
  rw [← h,all,← ha,← hb,← hc]
  simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.val_inj,E.injective.eq_iff]

private theorem ends {S : Skeleton} (e : Fin S.v ≃ V) (E : Fin S.e ≃ Overlap U 2)
    (el : ∀ a, (E a).val = {e (S.left a),e (S.right a)})
    (a : Fin S.e) (u v : Fin S.v) : S.Ends a u v ↔ (E a).val = {e u,e v} := by
  rw [el,← Finset.coe_inj,Finset.coe_insert,Finset.coe_insert,Finset.coe_singleton,
    Finset.coe_singleton,Set.pair_eq_pair_iff]
  simp only [Skeleton.Ends,e.injective.eq_iff]

end Overlap

structure Numbered {V X : Type} (U : V → Set X) where
  sk : Skeleton
  v : Fin sk.v ≃ V
  E : Fin sk.e ≃ Overlap U 2
  T : Fin sk.f ≃ Overlap U 3
  nerve : sk.Nerve (U ∘ v)
  tri : sk.Triangles
  dis : sk.Distinct
  ends : ∀ a i, i ∈ (E a).val ↔ i = v (sk.left a) ∨ i = v (sk.right a)
  sides : ∀ a t, a ∈ sk.sidesOf t ↔ (E a).val ⊆ (T t).val

theorem numbered [Fintype V] (U : V → Set X) (ne : ∀ v, (U v).Nonempty) :
    Nonempty (Numbered U) := by
  classical
  let e := (Fintype.equivFin V).symm
  let E := (Finite.equivFin (Overlap U 2)).symm
  let T := (Finite.equivFin (Overlap U 3)).symm
  have ends (a) : ∃ u v : Fin (Fintype.card V), (E a).val = {e u,e v} := by
    obtain ⟨u,v,_,eq⟩ := Finset.card_eq_two.mp (E a).property.1
    exact ⟨e.symm u,e.symm v,by simp [eq]⟩
  choose left right el using ends

  choose u v w uv uw vw labels using fun t => Finset.card_eq_three.mp (T t).property.1
  have meet (t) : (U (u t) ∩ U (v t) ∩ U (w t)).Nonempty := by
    obtain ⟨x,hx⟩ := (T t).property.2
    rw [labels t] at hx
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq] at hx
    exact ⟨x,⟨hx.1,hx.2.1⟩,hx.2.2⟩
  choose i j k ei ej ek using fun t => Overlap.edges E (uv t) (uw t) (vw t) (meet t)
  let S : Skeleton := ⟨_,_,_,left,right,i,j,k⟩
  have raw (t) : i t ≠ j t ∧ i t ≠ k t ∧ j t ≠ k t ∧
      ∀ a, a = i t ∨ a = j t ∨ a = k t ↔ (E a).val ⊆ (T t).val := by
    rw [labels t]
    exact Overlap.sides E (uv t) (uw t) (vw t) (ei t) (ej t) (ek t)
  have dis : S.Distinct := fun t => ⟨(raw t).1,(raw t).2.1,(raw t).2.2.1⟩
  have el (a) : (E a).val = {e (S.left a),e (S.right a)} := el a
  have end_iff := Overlap.ends (S := S) e E el
  refine ⟨⟨S,e,E,T,?_,?_,dis,fun a z => by simp [el],fun a t => ?_⟩⟩
  · constructor
    · intro a eq
      have c := (E a).property.1
      simp [el,eq] at c
    · intro a b u v ha hb
      exact E.injective (Subtype.ext (((end_iff a u v).mp ha).trans ((end_iff b u v).mp hb).symm))
    · intro u v
      change (U (e u) ∩ U (e v)).Nonempty ↔ _
      constructor
      · intro meet
        by_cases h : u = v
        · exact Or.inl h
        obtain ⟨a,ha⟩ := Overlap.edge E (e.injective.ne h) meet
        exact Or.inr ⟨a,(end_iff a u v).mpr ha⟩
      rintro (rfl|⟨a,ha⟩)
      · simpa using ne (e u)
      obtain ⟨x,hx⟩ := (E a).property.2
      rw [(end_iff a u v).mp ha] at hx
      exact ⟨x,hx _ (by simp),hx _ (by simp)⟩
    intro u v w uv vw uw meet
    have p := e.injective.ne uv
    have q := e.injective.ne uw
    have r := e.injective.ne vw
    obtain ⟨a,b,c,ha,hb,hc⟩ := Overlap.edges E p q r meet
    obtain ⟨t,ht⟩ := Overlap.face T p q r meet
    obtain ⟨ab,ac,bc,sub⟩ := Overlap.sides E p q r ha hb hc
    refine ⟨a,b,c,t,(end_iff _ _ _).mpr ha,(end_iff _ _ _).mpr hb,
      ((end_iff _ _ _).mpr hc).symm,?_⟩
    obtain ⟨ij,ik,jk⟩ := dis t
    apply (List.perm_ext_iff_of_nodup (by simp [ab,ac,bc]) (by simp [ij,ik,jk])).mpr
    intro d
    have sub' := (raw t).2.2.2 d
    rw [ht] at sub'
    simpa using (sub d).trans sub'.symm
  · intro t
    refine ⟨e.symm (u t),e.symm (v t),e.symm (w t),?_,?_,?_⟩ <;>
      rw [end_iff,e.apply_symm_apply,e.apply_symm_apply]
    · exact ei t
    · exact ej t
    exact ek t
  simpa only [Skeleton.sidesOf,Finset.mem_insert,Finset.mem_singleton] using (raw t).2.2.2 a

end
end WeakSakuma.Terminal
end
