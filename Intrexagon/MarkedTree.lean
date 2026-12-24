module

public import Intrexagon.MarkRemoval

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Engulf
open Set Filter Topology Metric Flow Turn Stack
noncomputable section

open PlaneEngulf
open scoped Classical

structure Tree (s : Finset (Set Z)) : Prop where
  cp : ∀ i ∈ s, IsCompact i
  cv : ∀ i ∈ s, Convex ℝ i
  ne : ∀ i ∈ s, i.Nonempty
  no3 : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → Disjoint (i ∩ j) k
  conn : IsConnected (region s)
  ext : IsPathConnected (region s)ᶜ

variable {s t : Finset (Set Z)} {L N O W V U r : Set Z} {p : Z}

theorem Tree.compact (tree : Tree s) (sub : t ⊆ s) : IsCompact (region t) :=
  t.isCompact_biUnion (f := id) (fun i hi => tree.cp i (sub hi))

theorem Tree.shrink (tree : Tree s)
    (cw : IsClosed W) (vw : Convex ℝ W) (pw : p ∈ W)
    (protect : Convex ℝ V) (mark : W ⊆ V)
    (space : ∀ L ∈ s, (L ∩ closure V).Nonempty → (L ∩ W).Nonempty)
    (op : IsOpen U) (sub : region s ⊆ U) (ov : IsOpen O) (pv : p ∈ O) (pr : p ∈ r)
    (t : Finset (Set Z)) (ts : t ⊆ s) (ct : IsConnected (region t)) (rt : r ∈ t)
    (marked : IsConnected (W ∩ region t)) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (region t) O ∧ MapsTo F V V := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have su (i) (hi : i ∈ t) : i ⊆ U := fun _ h => sub (mem_iUnion₂.mpr ⟨i,ts hi,h⟩)
    by_cases other : (t.erase r).Nonempty
    · obtain ⟨L,hl,lr,N,hn,adj,con,touch,dis⟩ := prune tree.cp
        (fun i hi => (tree.cv i hi).isConnected (tree.ne i hi)) tree.no3 tree.ext ts ct rt other
      have et : t.erase L ⊆ t := Finset.erase_subset _ _
      have er : r ∈ t.erase L := Finset.mem_erase.mpr ⟨lr.symm,rt⟩
      have hp : p ∈ region (t.erase L) := mem_iUnion₂.mpr ⟨r,er,pr⟩
      have vb := tree.cv N (ts (et hn))
      rw [cover hl] at marked
      obtain ⟨keep,center⟩ := leaf_center (tree.cp _ (ts hl)).isClosed
        (tree.compact (et.trans ts)).isClosed vb cw vw adj
        (fun _ w => mem_iUnion₂.mpr ⟨N,hn,w⟩) touch marked ⟨pw,hp⟩
      obtain ⟨G,a,fg,mg,ag⟩ := ih _ (Finset.erase_ssubset hl) (et.trans ts) con er keep
      have inside : region (t.erase L) ⊆ G ⁻¹' O := mg
      rw [cover hn] at inside
      have cb : IsClosed (region ((t.erase L).erase N)) :=
        (tree.compact ((Finset.erase_subset _ _).trans (et.trans ts))).isClosed
      obtain ⟨F,b,ff,mf,af⟩ := place_leaf (tree.cp _ (ts hl)) (tree.cv _ (ts hl))
        vb cb dis op (su _ hl) (ov.preimage G.continuous) inside protect mark
        (space _ (ts hl)) center
      refine ⟨F.trans G,b.trans a,fun _ hx => (congrArg G (ff hx)).trans (fg hx),?_,
        fun _ m => ag (af m)⟩
      rw [cover hl,cover hn]
      exact mf
    have eq : region t = r := by
      rw [cover rt]
      apply union_eq_self_of_subset_right
      intro x hx
      obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp hx
      exact (other ⟨i,hi⟩).elim
    rw [eq]
    obtain ⟨F,a,f,m,v⟩ := contract (tree.cp _ (ts rt)) (tree.cv _ (ts rt)) pr op (su _ rt) ov pv
    exact ⟨F,a,f,m,v _ protect (mark pw)⟩

theorem Tree.engulf (tree : Tree s)
    (kw : IsCompact W) (vw : Convex ℝ W) (pw : p ∈ W) (ws : W ⊆ region s)
    (protect : Convex ℝ V) (mark : W ⊆ V)
    (space : ∀ L ∈ s, (L ∩ closure V).Nonempty → (L ∩ W).Nonempty)
    (op : IsOpen U) (sub : region s ⊆ U) (ov : IsOpen O) (pv : p ∈ O) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (region s) O ∧ MapsTo F V V := by
  obtain ⟨r,hr,pr⟩ := mem_iUnion₂.mp (ws pw)
  apply tree.shrink kw.isClosed vw pw protect mark space op sub ov pv pr s
    (Finset.Subset.refl _) tree.conn hr
  rw [inter_eq_self_of_subset_left ws]
  exact vw.isConnected ⟨p,pw⟩

theorem Tree.protected (tree : Tree s)
    (kw : IsCompact W) (vw : Convex ℝ W) (oo : IsOpen O) (inside : W ⊆ O) :
    ∃ V, IsOpen V ∧ Convex ℝ V ∧ W ⊆ V ∧ V ⊆ O ∧
      ∀ L ∈ s, (L ∩ closure V).Nonempty → (L ∩ W).Nonempty := by
  let t := s.filter fun L => ¬ (L ∩ W).Nonempty
  have a : W ⊆ O \ region t := by
    refine fun x m => ⟨inside m,?_⟩
    intro e
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp e
    exact (Finset.mem_filter.mp hi).2 ⟨x,hx,m⟩
  obtain ⟨r,pos,f⟩ := kw.exists_cthickening_subset_open
    (oo.sdiff (tree.compact (Finset.filter_subset _ _)).isClosed) a
  refine ⟨thickening r W,isOpen_thickening,vw.thickening _,self_subset_thickening pos _,
    fun _ m => (f (thickening_subset_cthickening _ _ m)).1,?_⟩
  rintro L m ⟨x,mx,z⟩
  by_contra n
  exact (f (closure_thickening_subset_cthickening _ _ z)).2
    (mem_iUnion₂.mpr ⟨L,Finset.mem_filter.mpr ⟨m,n⟩,mx⟩)

theorem Tree.simple (tree : Tree s) (hp : p ∈ region s) (op : IsOpen U)
    (sub : region s ⊆ U) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ F : Z ≃ₜ Z, PL.Made F ∧ EqOn F id Uᶜ ∧ MapsTo F (region s) V := by
  obtain ⟨T,_,c,m,_,w⟩ := tree.protected isCompact_singleton (convex_singleton p)
    ov (singleton_subset_iff.mpr pv)
  obtain ⟨F,a,e,g,_⟩ := tree.engulf isCompact_singleton (convex_singleton p) rfl
    (singleton_subset_iff.mpr hp) c m w op sub ov pv
  exact ⟨F,a,e,g⟩

def Germ (G : Z ≃ₜ Z) (x : Z) : Prop := (G : Z → Z) =ᶠ[𝓝 x] id

theorem Germ.here {G : Z ≃ₜ Z} {x : Z} (n : Germ G x) : G x = x := n.eq_of_nhds

theorem Germ.inverse {G : Z ≃ₜ Z} {x : Z} (n : Germ G x) : Germ G.symm x :=
  (show ∀ᶠ y in 𝓝 x, G y = y from n).mono fun _ e => G.symm_apply_eq.mpr e.symm

theorem Germ.join {G H : Z ≃ₜ Z} {x : Z} (g : Germ G x) (h : Germ H x) :
    Germ (G.trans H) x := by
  filter_upwards [g,h] with y a b
  exact (congrArg H a).trans b

theorem tighter (k : IsCompact W) (o : IsOpen U) (sub : W ⊆ U) :
    ∃ A, IsOpen A ∧ W ⊆ A ∧ ∀ G : Z ≃ₜ Z, EqOn G id Aᶜ → ∀ x ∉ U, Germ G x := by
  obtain ⟨d,p,a⟩ := k.exists_cthickening_subset_open o sub
  refine ⟨thickening d W,isOpen_thickening,self_subset_thickening p _,?_⟩
  intro G g x n
  have off : x ∉ closure (thickening d W) := fun m => n (a (closure_thickening_subset_cthickening _ _ m))
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds off] with y h
  exact g (fun e => h (subset_closure e))

theorem compress_germs {K E : Set Z} {a : Z}
    (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a)
    (hp : p ∈ pathComponentIn Kᶜ a) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : Z ≃ₜ Z, PL.Made G ∧ (∀ x ∉ pathComponentIn Kᶜ a, Germ G x) ∧ MapsTo G E V := by
  obtain ⟨s,inside,out,k,v,n,t,c,d⟩ := PlaneHull.cell_tree cl ck ha bounded
    (cp.insert p) (insert_subset hp sub)
  have m : insert p E ⊆ region s := inside.trans interior_subset
  have tree : Tree s := ⟨k,v,n,t,c,d⟩
  obtain ⟨A,o,g,r⟩ := tighter (tree.compact (Finset.Subset.refl _))
    (cl.isOpen_compl.pathComponentIn a) out
  obtain ⟨G,w,e,h⟩ := tree.simple (m (mem_insert _ _)) o g ov pv
  exact ⟨G,w,r G e,fun _ x => h (m (Or.inr x))⟩

theorem compress {K E : Set Z} {a : Z}
    (cl : IsClosed K) (ck : IsConnected K) (ha : a ∉ K)
    (bounded : Bornology.IsBounded (pathComponentIn Kᶜ a))
    (cp : IsCompact E) (sub : E ⊆ pathComponentIn Kᶜ a)
    (hp : p ∈ pathComponentIn Kᶜ a) (ov : IsOpen V) (pv : p ∈ V) :
    ∃ G : Z ≃ₜ Z, PL.Made G ∧ EqOn G id (pathComponentIn Kᶜ a)ᶜ ∧ MapsTo G E V := by
  obtain ⟨G,g,e,m⟩ := compress_germs cl ck ha bounded cp sub hp ov pv
  exact ⟨G,g,fun _ h => (e _ h).here,m⟩

theorem Tree.exits {Y : Set Z} (tree : Tree s)
    (kw : IsCompact W) (vw : Convex ℝ W) (pw : p ∈ W) (ws : W ⊆ region s)
    (oy : IsClosed Y) (ex : Y ∩ frontier (region s) ⊆ W)
    (op : IsOpen U) (sub : region s ⊆ U)
    (ov : IsOpen O) (ok : W ⊆ O) :
    ∃ H : Z ≃ₜ Z, PL.Made H ∧ (∀ x ∉ U, Germ H x) ∧
      ∀ y ∈ Y, H y ∈ O ∨ (y ∉ region s ∧ Germ H y) := by
  obtain ⟨V,v,c,w,u,h⟩ := tree.protected kw vw ov ok
  let B := U ∩ (Yᶜ ∪ interior (region s) ∪ V)
  have bo : IsOpen B := op.inter ((oy.isOpen_compl.union isOpen_interior).union v)
  have sb : region s ⊆ B := by
    intro x mx
    refine ⟨sub mx,?_⟩
    by_cases y : x ∈ Y
    · by_cases i : x ∈ interior (region s)
      · exact Or.inl (Or.inr i)
      exact Or.inr (w (ex ⟨y,subset_closure mx,i⟩))
    exact Or.inl (Or.inl y)
  obtain ⟨A,o,q,t⟩ := tighter (tree.compact (Finset.Subset.refl _)) bo sb
  obtain ⟨H,a,e,m,k⟩ := tree.engulf kw vw pw ws c w h o q ov (ok pw)
  refine ⟨H,a,fun _ x => t H e _ (fun b => x b.1),?_⟩
  intro y my
  by_cases d : y ∈ region s
  · exact Or.inl (m d)
  by_cases q : y ∈ B
  · rcases q.2 with (n|i)|z
    · exact (n my).elim
    · exact (d (interior_subset i)).elim
    exact Or.inl (u (k z))
  exact Or.inr ⟨d,t H e y q⟩

end
end Tame.Engulf

end
