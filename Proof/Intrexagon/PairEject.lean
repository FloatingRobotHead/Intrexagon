module

public import Intrexagon.MiddleData

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Level
open Set Filter Topology Metric Chord Placed Support Flow Turn Stack
noncomputable section

open Clear
variable {J : Camera} {K : Knot} {p t a b c d i j k x y z L l r R : ℝ} {f g : ℝ → Strip}
  {I P Q D B W V : Set ℝ} {F : Set Strip} {δ : ℝ} {M N : Strip ≃ₜ Strip} {u v : Z} {H : Set Z}

structure SingleJoint (f : ℝ → Strip) (L l r R b : ℝ) : Prop where
  mem : b ∈ Icc L R
  only : ∀ i ∈ ({l,r} : Set ℝ), (f i).2 = (f b).2 → i = b

theorem PairFrame.single (h : PairFrame f L l r R)
    (d : (f l).2 ≠ (f r).2) (c : b ∈ ({l,r} : Set ℝ)) : SingleJoint f L l r R b := by
  rcases c with c|c
  · subst b
    refine ⟨h.cuts.1,?_⟩
    rintro i (e|e) u
    · exact e
    exact (d (u.symm.trans (congrArg (fun s => (f s).2) (mem_singleton_iff.mp e)))).elim
  rw [mem_singleton_iff] at c
  subst b
  refine ⟨h.cuts.2,?_⟩
  rintro i (e|e) u
  · subst i
    exact (d u).elim
  exact mem_singleton_iff.mp e

theorem PairFrame.rank_at (_h : PairFrame f L l r R) (m : i ∈ Icc L R)
    (nl : i ≠ l) (nr : i ≠ r) :
    ∀ᶠ j in 𝓝[Icc L R] i, (j ∈ Ioo l r ↔ i ∈ Ioo l r) ∧
      (j ∈ wings L l r R ↔ i ∈ wings L l r R) := by
  have a := split_stable (show SplitAt L l R (Ico L l) (Ioc l R) from .inl ⟨rfl,rfl⟩) m nl
  have c := split_stable (show SplitAt L r R (Ico L r) (Ioc r R) from .inl ⟨rfl,rfl⟩) m nr
  filter_upwards [self_mem_nhdsWithin,a,c] with j w v z
  exact ⟨⟨fun t => ⟨(v.2.mp ⟨t.1,w.2⟩).1,(z.1.mp ⟨w.1,t.2⟩).2⟩,
    fun t => ⟨(v.2.mpr ⟨t.1,m.2⟩).1,(z.1.mpr ⟨m.1,t.2⟩).2⟩⟩,or_congr v.1 z.2⟩

theorem SingleJoint.uniform (s : SingleJoint f L l r R b)
    (h : PairFrame f L l r R) (g : WeakErrors f (Icc L R) (Ioo l r) (wings L l r R)) :
    AwayUniform f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) b (f b).2 := by
  apply away_adverse h.pieces (middle_disjoint _ _ _ _) g
  intro i e n
  have ne : i ∉ ({l,r} : Set ℝ) := fun v => n (s.only _ v e.2)
  exact h.rank_at e.1 (fun v => ne (.inl v)) (fun v => ne (.inr v))

def ColumnFree (F : Set Strip) (u : Z) : Prop :=
  ∀ x : Strip, x.2 = u → x ∉ F

theorem ColumnFree.free (h : ColumnFree F u) : Tame.Clear.Free f I F u :=
  fun _ m => h _ m.2

abbrev PairEjection (f : ℝ → Strip) (L l r R : ℝ) (F : Set Strip)
    (u : Z) (B : Set ℝ) (M : Strip ≃ₜ Strip) :=
  Eject f (Icc L R) (adverse f (Ioo l r) (wings L l r R)) F u B M

theorem MiddleData.ejected (h : MiddleData J K p L l t r R f)
    (e : PairEjection f L l r R F u B M) : MiddleData J K p L l t r R (M ∘ f) :=
  ⟨h.target,h.survey,h.dust,h.frame.moved e.thin,h.traces.ejected h.frame.pieces e⟩

theorem SingleJoint.ejected (s : SingleJoint f L l r R b)
    (h : PairFrame f L l r R) (e : PairEjection f L l r R F (f b).2 B M)
    (n : M (f b) = f b) : SingleJoint (M ∘ f) L l r R b := by
  refine ⟨s.mem,?_⟩
  intro i m z
  have k : i ∈ Icc L R := m.elim (fun a => a.symm ▸ h.cuts.1)
    (fun a => (mem_singleton_iff.mp a).symm ▸ h.cuts.2)
  simp only [Function.comp_apply,n] at z
  exact s.only _ m (e.visits (show i ∈ visits (M ∘ f) (Icc L R) (f b).2 from ⟨k,z⟩)).2

def RemovableAt (f : ℝ → Strip) (I : Set ℝ) (b : ℝ) (B : Set ℝ) :=
  ∀ i ∈ B, i ∈ visits f I (f b).2 → ∃ V ∈ 𝓝 i, CanEject f I V b (f b).2

theorem MiddleData.removable_cover (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (v : RemovableAt f (Icc L R) b B) :
    ReservedCover f (Icc L R) (Ioo l r) (wings L l r R) b {b} ∅ B := by
  intro i m y
  obtain ⟨V,n,z,U,T,res⟩ := v i m y
  have sm := h.weak.small
  rw [← adverse_bad h.frame.pieces] at sm
  exact ⟨V,n,res.available z s.mem h.frame.whole h.frame.cont h.frame.inj
    h.frame.thin sm (s.uniform h.frame h.weak)⟩

theorem MiddleData.eject_compact (h : MiddleData J K p L l t r R f)
    (s : SingleJoint f L l r R b) (cf : IsClosed F) (fr : ColumnFree F (f b).2)
    (k : IsCompact B) (loc : ∀ i ∈ B, i ∈ visits f (Icc L R) (f b).2 →
      ∃ V ∈ 𝓝 i, CanEject f (Icc L R) V b (f b).2) (pos : 0 < δ) :
    ∃ M, Stack.Small M δ ∧ PairEjection f L l r R F (f b).2 B M ∧ Still f (Icc L R) M b := by
  exact (h.removable_cover s loc).start h.frame.pieces h.frame.thin cf fr.free k pos

end
end Tame.Level

end
