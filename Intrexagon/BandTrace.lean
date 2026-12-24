module

public import Intrexagon.TraceWindow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Tip
open Set Filter Topology Metric Level Flow Turn Stack
noncomputable section

def shadow (f : ℝ → Strip) (D : Set ℝ) := (fun i => (f i).2) '' D

def portion (f : ℝ → Strip) (D : Set ℝ) (l r : ℝ) :=
  {i ∈ D | (f i).1 ∈ Icc l r}

structure LowTrace (f : ℝ → Strip) (P : Set ℝ) (b l r : ℝ) (E : Set Z) : Prop where
  comp : IsCompact E
  conn : IsPreconnected E
  hit : (f b).2 ∈ E
  other : ∃ v ∈ E, v ≠ (f b).2
  inside : E ⊆ shadow f (portion f (insert b P) l r)
  near : ∃ ρ > 0, ∀ i ∈ portion f (insert b P) l r, dist (f i).2 (f b).2 < ρ → (f i).2 ∈ E

variable {A b C e i j l r z : ℝ} {P Q D : Set ℝ} {f : ℝ → Strip} {F : Set Strip}

theorem compact_portion (k : IsCompact D) (c : ContinuousOn f D) (l r : ℝ) :
    IsCompact (portion f D l r) :=
  k.of_isClosed_subset (c.fst.preimage_isClosed_of_isClosed k.isClosed isClosed_Icc)
    (fun _ a => a.1)

theorem Windows.window {p : ℝ → Prop} (w : Windows f D b) (mi : i ∈ D)
    (e : (f i).2 = (f b).2) (g : ∀ᶠ j in 𝓝[D] i, p j) :
    ∃ x z, x < z ∧ Icc x z ⊆ D ∧ Icc x z ∈ 𝓝[D] i ∧
      (i = b → x = b ∨ z = b) ∧ ∀ j ∈ Icc x z, p j := by
  obtain ⟨a,c,ac,sub,n,d⟩ := w i mi e
  have m := mem_of_mem_nhdsWithin mi n
  obtain ⟨x,z,l,s,r,t⟩ := Tip.window ac m (g.filter_mono (nhdsWithin_mono _ sub))
  refine ⟨x,z,l,s.trans sub,nhdsWithin_le_of_mem n r,?_,t⟩
  intro eq
  have v := mem_of_mem_nhdsWithin m r
  rcases d eq with h|h
  · exact Or.inl (le_antisymm (v.1.trans_eq eq) (h ▸ (s (left_mem_Icc.mpr l.le)).1))
  exact Or.inr (le_antisymm ((s (right_mem_Icc.mpr l.le)).2.trans_eq h) (eq ▸ v.2))

theorem full_window (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r)
    (mi : i ∈ portion f (insert b P) l r) (y : (f i).2 = (f b).2) :
    ∃ x z, x < z ∧ Icc x z ⊆ portion f (insert b P) l r ∧
      Icc x z ∈ 𝓝[portion f (insert b P) l r] i := by
  have sub := h.sub.1
  have ii := sub mi.1
  have in0 : (f i).1 ∈ Ioo l r :=
    ⟨mi.2.1.lt_of_ne (s.left i ii y).symm,mi.2.2.lt_of_ne (s.right i ii y)⟩
  have local0 := (h.tk.cont.fst.mono sub i mi.1).eventually (Ioo_mem_nhds in0.1 in0.2)
  obtain ⟨v,w,lt,g,m,_,e⟩ := h.windows.1.window mi.1 y local0
  exact ⟨v,w,lt,fun j t => ⟨g t,Ioo_subset_Icc_self (e j t)⟩,
    nhdsWithin_mono i (show portion f (insert b P) l r ⊆ insert b P from fun _ y => y.1) m⟩

theorem trace_low (h : Site f A b C P Q F) (s : Slice f A b C P Q F l r)
    (hit : (f b).2 ∈ shadow f (portion f (insert b P) l r)) :
    ∃ E, LowTrace f P b l r E := by
  let D := portion f (insert b P) l r
  let B := shadow f D
  let E := closure (connectedComponentIn B (f b).2)
  obtain ⟨k,m⟩ := And.intro h.compact.1 h.sub.1
  have kd : IsCompact D := compact_portion k (h.tk.cont.mono m) _ _
  have sub : D ⊆ Icc A C := fun _ a => m a.1
  have c := h.tk.cont.snd.mono sub
  have cb : IsCompact B := kd.image_of_continuousOn c
  have inc : E ⊆ B := closure_minimal (connectedComponentIn_subset _ _) cb.isClosed
  have localE (i) (mi : i ∈ D) (y : (f i).2 = (f b).2) :
      ∃ x z, x < z ∧ Icc x z ⊆ D ∧ Icc x z ∈ 𝓝[D] i ∧ shadow f (Icc x z) ⊆ E := by
    obtain ⟨x,z,lt,sub,t⟩ := full_window h s mi y
    refine ⟨x,z,lt,sub,t,Subset.trans ?_ subset_closure⟩
    have w := isPreconnected_Icc.image _ (c.mono sub)
    exact w.subset_connectedComponentIn ⟨i,mem_of_mem_nhdsWithin mi t,y⟩ (image_mono sub)
  refine ⟨E,cb.of_isClosed_subset isClosed_closure inc,
    isPreconnected_connectedComponentIn.closure,subset_closure (mem_connectedComponentIn hit),
    ?_,inc,?_⟩
  · obtain ⟨i,mi,eq⟩ := hit
    obtain ⟨x,z,lt,d,_,w⟩ := localE i mi eq
    obtain ⟨j,mj,n⟩ := separates (h.thin (f b).2) lt (d.trans sub)
    exact ⟨_,w ⟨_,mj,rfl⟩,n⟩
  refine localize (p := fun i => (f i).2 ∈ E) kd c ?_
  intro i mi y
  obtain ⟨x,z,_,_,t,w⟩ := localE i mi y
  exact (eventually_mem_set.mpr t).mono fun j mj => w ⟨j,mj,rfl⟩

end
end Tame.Tip

end
