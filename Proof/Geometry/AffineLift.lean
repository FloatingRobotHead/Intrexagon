module
public import FlatAxes

@[expose] public section
namespace WeakSakuma
open Set Topology Function Metric
noncomputable section

def squeeze (c t : I) : I := Icc.convexComb halfLevel t c

theorem squeeze_strict {c : I} (p : 0 < c) : StrictMono (squeeze c) :=
  fun u v h => add_lt_add_right (mul_lt_mul_of_pos_left (show u.val < v.val from h)
    (show 0 < c.val from p)) ((1-c.val)*halfLevel.val)

theorem squeeze_emb {c : I} (p : 0 < c) : IsEmbedding (squeeze c) := by
  have k : Continuous (squeeze c) :=
    Icc.continuous_convexComb_prod.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact (k.isClosedEmbedding (squeeze_strict p).injective).isEmbedding

theorem squeeze_affine (c : I) : AffineLevel (squeeze c) :=
  ⟨(1-c.val)*halfLevel.val,c.val,fun _ => rfl⟩

theorem squeeze_center (c : I) : squeeze c halfLevel = halfLevel :=
  Icc.convexComb_eq _ _

theorem shrink_affine {O : Set (T × I × I)} (op : IsOpen O)
    (inO : ∀ s, (s,halfLevel,halfLevel) ∈ O) :
    ∃ r : I → I, IsEmbedding r ∧ AffineLevel r ∧ r halfLevel = halfLevel ∧
      ∀ s u v, (s,r u,r v) ∈ O := by
  let g (z : (T × I × I) × I) :=
    (z.1.1,squeeze z.2 z.1.2.1,squeeze z.2 z.1.2.2)
  have cg : Continuous g := by unfold g squeeze Icc.convexComb; fun_prop
  have m : univ ×ˢ {0} ⊆ g ⁻¹' O := by
    rintro ⟨⟨s,u,v⟩,c⟩ ⟨_,rfl⟩
    simpa [g,squeeze] using inO s
  obtain ⟨A,B,_,oB,full,center,inc⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (op.preimage cg) m
  have z : (0:I) ∈ closure (Ioi (0:I)) := by
    rw [closure_Ioi' ⟨1,zero_lt_one⟩]
    exact le_rfl
  obtain ⟨c,i,p⟩ := mem_closure_iff.mp z B oB (center rfl)
  exact ⟨squeeze c,squeeze_emb p,squeeze_affine c,squeeze_center c,fun s u v =>
    inc (show ((s,u,v),c) ∈ A ×ˢ B from ⟨full trivial,i⟩)⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : StandardDisk → X} {q : X → R3}
    {γ η : T → StandardDisk} {U : Set X}

theorem ProjectedGerm.affine_lift (G : ProjectedGerm q f γ η)
    (home : IsLocalHomeomorphOn q U) (op : IsOpen U)
    (emb : IsEmbedding (f ∘ γ)) (sub : range (f ∘ γ) ⊆ U) :
    ∃ (r : I → I) (j : T × I × I → X), IsEmbedding r ∧ AffineLevel r ∧
      r halfLevel = halfLevel ∧ IsEmbedding j ∧ (∀ s, j (s,halfLevel,halfLevel) = f (γ s)) ∧
      ∀ s u v, q (j (s,u,v)) = G.k (s,r u,r v) := by
  obtain ⟨c,core,inv⟩ := Perturb.graph_chart home op ⟨f ∘ γ,emb.continuous⟩
    isCompact_univ univ_nonempty (fun s _ => sub (mem_range_self s))
  let g (z : T × I × I) := (z.1,G.k z)
  let h (z : T × I × I) := (c (g z)).2
  let a (s : T) := (s,halfLevel,halfLevel)
  have ca : Continuous a := continuous_id.prodMk continuous_const
  have cg : Continuous g := continuous_fst.prodMk G.ck
  let O := g ⁻¹' c.source
  have oO : IsOpen O := c.open_source.preimage cg
  have mid (s) : g (a s) = (s,q (f (γ s))) := by simp only [g,a,G.hor,G.start]
  have near (s) : a s ∈ O := by
    change g (a s) ∈ c.source
    rw [mid]
    exact (core s (mem_univ _)).1
  have hm (s) : h (a s) = f (γ s) := by
    change (c (g (a s))).2 = _
    rw [mid]
    exact congrArg Prod.snd (core s (mem_univ _)).2
  have hc : ContinuousOn h O := (c.continuousOn.comp cg.continuousOn (fun _ hz => hz)).snd
  have proj (z) (hz : z ∈ O) : q (h z) = G.k z := (inv _ hz).2
  have inj : InjOn h (range a) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    rw [hm,hm] at e
    exact congrArg a (emb.injective e)
  obtain ⟨V,ov,sv,iv⟩ := inj.exists_isOpen_superset (isCompact_range ca)
    (by rintro _ ⟨s,rfl⟩; exact hc.continuousAt (oO.mem_nhds (near s)))
    (by
      rintro _ ⟨s,rfl⟩
      obtain ⟨B,n,b⟩ := G.loc s
      refine ⟨O ∩ B,Filter.inter_mem (oO.mem_nhds (near s)) n,?_⟩
      intro x hx y hy e
      apply b hx.2 hy.2
      rw [← proj x hx.1,← proj y hy.1,e])
  obtain ⟨r,er,ar,fix,small⟩ :=
    shrink_affine (oO.inter ov) (fun s => ⟨near s,sv (mem_range_self s)⟩)
  let R : T × I × I → T × I × I := Prod.map id (Prod.map r r)
  have eR : IsEmbedding R := IsEmbedding.id.prodMap (er.prodMap er)
  have mem (z) : R z ∈ O ∩ V := small z.1 z.2.1 z.2.2
  have cj : Continuous (h ∘ R) := hc.comp_continuous eR.continuous (fun z => (mem z).1)
  have ij : Injective (h ∘ R) := fun x y e => eR.injective (iv (mem x).2 (mem y).2 e)
  refine ⟨r,h ∘ R,er,ar,fix,(cj.isClosedEmbedding ij).isEmbedding,?_,fun s u v => ?_⟩
  · intro s
    change h (s,r halfLevel,r halfLevel) = _
    rw [fix]
    exact hm s
  · exact proj _ (mem (s,u,v)).1

end
end WeakSakuma
end
