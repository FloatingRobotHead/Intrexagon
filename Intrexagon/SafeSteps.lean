module

public import Intrexagon.MotionGroups

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Flow
open Set Filter Topology Turn PL Stack
noncomputable section

def safeSign (k : ℝ → Strip) (E : Set Times) (i : ℝ) (dir : ℝ) :=
  ∀ j, (i,j) ∈ closure E → (k i).2 = (k j).2 →
    ∀ᶠ w in 𝓝 (i,j), w ∈ E → dir * ((k w.2).2.2 - (k w.1).2.2) ≤ 0

structure Review (k : ℝ → Strip) (I : Set ℝ) (E : Set Times) : Prop where
  comp : IsCompact I
  cont : ContinuousOn k I
  inj : InjOn k I
  inside : E ⊆ I ×ˢ I
  sameX : ∀ w ∈ E, (k w.1).2.1 = (k w.2).2.1

variable {k : ℝ → Strip} {I : Set ℝ} {E : Set Times} {i dir : ℝ}

def wrongWay (k : ℝ → Strip) (E : Set Times) (dir : ℝ) :=
  {w : Times | w ∈ E ∧ 0 < dir * ((k w.2).2.2 - (k w.1).2.2)}

def gapEvent (k : ℝ → Strip) (dir : ℝ) (w : Times) : Event :=
  (k w.1,dir * ((k w.2).2.2 - (k w.1).2.2))

def events (k : ℝ → Strip) (E : Set Times) (dir : ℝ) : Set Event :=
  gapEvent k dir '' wrongWay k E dir

theorem rising_event {j} (d : (i,j) ∈ E) (lt : (k i).2.2 < (k j).2.2) :
    (k i,(k j).2.2 - (k i).2.2) ∈ events k E 1 :=
  ⟨(i,j),⟨d,by rw [one_mul]; exact sub_pos.mpr lt⟩,Prod.ext rfl (one_mul _)⟩

theorem falling_event {j} (d : (i,j) ∈ E) (lt : (k j).2.2 < (k i).2.2) :
    (k i,(k i).2.2 - (k j).2.2) ∈ events k E (-1) :=
  ⟨(i,j),⟨d,by rw [neg_one_mul,neg_sub]; exact sub_pos.mpr lt⟩,
    Prod.ext rfl ((neg_one_mul _).trans (neg_sub _ _))⟩

theorem Review.bounds (h : Review k I E) : closure E ⊆ I ×ˢ I :=
  closure_minimal h.inside (h.comp.prod h.comp).isClosed

theorem Review.agree (h : Review k I E) {w} (m : w ∈ closure E) :
    (k w.1).2.1 = (k w.2).2.1 := by
  have c := h.cont.prodMap h.cont
  have a : Tendsto (Prod.map k k) (𝓝[I ×ˢ I] w) (𝓝 (Prod.map k k w)) := c w (h.bounds m)
  have o : ∃ᶠ u in 𝓝[I ×ˢ I] w, u ∈ E :=
    frequently_nhdsWithin_iff.mpr ((mem_closure_iff_frequently.mp m).mono fun _ e => ⟨e,h.inside e⟩)
  exact tendsto_nhds_unique_of_frequently_eq a.fst_nhds.snd_nhds.fst_nhds
    a.snd_nhds.snd_nhds.fst_nhds (o.mono fun _ e => h.sameX _ e)

theorem Review.noRisk (h : Review k I E) (mi : i ∈ I) (nz : dir ≠ 0)
    (s : safeSign k E i dir) :
    (k i,0) ∉ closure (events k E dir) := by
  let C := wrongWay k E dir
  have sub : closure C ⊆ closure E := closure_mono (fun _ m => m.1)
  have pc := h.comp.prod h.comp
  have cp : IsCompact (closure C) := pc.of_isClosed_subset isClosed_closure (sub.trans h.bounds)
  have c := (h.cont.prodMap h.cont).mono (sub.trans h.bounds)
  have v : ContinuousOn (gapEvent k dir) (closure C) :=
    c.fst.prodMk (continuousOn_const.mul (c.snd.snd.snd.sub c.fst.snd.snd))
  have inc : closure (gapEvent k dir '' C) ⊆ gapEvent k dir '' closure C :=
    closure_minimal (image_mono subset_closure) (cp.image_of_continuousOn v).isClosed
  intro m
  obtain ⟨⟨a,b⟩,h0,eq⟩ := inc m
  have e := sub h0
  obtain ⟨r,z⟩ := Prod.mk.inj eq
  obtain rfl : a = i := h.inj (h.bounds e).1 mi r
  have y : (k b).2.2 = (k a).2.2 := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)
  obtain ⟨_,⟨m,p⟩,t⟩ := ((mem_closure_iff_frequently.mp h0).and_eventually
    (s b e (Prod.ext (h.agree e) y.symm))).exists
  exact p.not_ge (t m)

def groupSigns (k : ℝ → Strip) (E : Set Times) (S : Set ℝ) :=
  ∀ T ⊆ S, IsPreconnected T →
    (∀ i ∈ T, safeSign k E i 1) ∨ ∀ i ∈ T, safeSign k E i (-1)

variable {S : Set ℝ}

theorem Review.permit (h : Review k I E) (sub : S ⊆ I) (ok : groupSigns k E S) :
    ∀ x ∈ S, MapsTo k (connectedComponentIn S x) {z : Strip | (z,0) ∉ closure (events k E 1)} ∨
      MapsTo k (connectedComponentIn S x) {z : Strip | (z,0) ∉ closure (events k E (-1))} := by
  intro i _
  have q := connectedComponentIn_subset S i
  exact (ok _ q isPreconnected_connectedComponentIn).imp
    (fun a _ m => h.noRisk (sub (q m)) one_ne_zero (a _ m)) (fun b _ m => h.noRisk (sub (q m)) (neg_ne_zero.mpr one_ne_zero) (b _ m))

end
end Tame.Flow

end
