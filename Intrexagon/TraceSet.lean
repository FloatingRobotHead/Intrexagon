module

public import Intrexagon.Window
public import Tame.LineList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.View
open Set Filter Topology Ray Ray.Box
noncomputable section

def changes (K : Knot) (t : ℝ) : Set ℝ :=
  {x | ∀ U ∈ 𝓝 x, Turns K t U}

def onRay (K : Knot) (t : ℝ) (n : Space) : Set ℝ :=
  K.curve ⁻¹' axisLine (K.curve t) n

variable {K : Knot} {t x y : ℝ} {n : Space} {I J : Set ℝ}

theorem onRay_closed (K : Knot) (t : ℝ) (n : Space) :
    IsClosed (onRay K t n) :=
  (axisLine_closed _ _).preimage K.continuous

theorem on_self (K : Knot) (t x : ℝ) : x ∈ onRay K t (ray K t x) :=
  show ray K t x ∈ Submodule.span ℝ {ray K t x} from
    Submodule.subset_span (mem_singleton _)

theorem onRay_unique (hx : x ∈ Ioo t (t+1)) (mem : x ∈ onRay K t n) :
    onRay K t (ray K t x) = onRay K t n := by
  have same : axisLine (K.curve t) (K.curve x - K.curve t) = axisLine (K.curve t) n :=
    chord_line (by simp [axisLine]) mem (knot_distinct K hx.1 hx.2)
  exact congrArg (fun v => K.curve ⁻¹' v) same

theorem stops (h : x ∉ changes K t) : ∃ n, x ∈ interior (onRay K t n) := by
  unfold changes at h
  simp only [mem_ofPred_eq, Turns] at h
  push Not at h
  obtain ⟨U,hU,n,s⟩ := h
  exact ⟨n,mem_interior_iff_mem_nhds.mpr (mem_of_superset hU (fun u hu => s u hu))⟩

theorem same_ray (conn : IsPreconnected I) (sub : I ⊆ Ioo t (t+1))
    (hx : x ∈ I) (hit : x ∈ onRay K t n)
    (avoid : ∀ q ∈ I, q ∈ onRay K t n → q ∉ changes K t) : I ⊆ onRay K t n := by
  have inside (q : ℝ) (hq : q ∈ I) (onq : q ∈ onRay K t n) :
      q ∈ interior (onRay K t n) := by
    obtain ⟨v,hv⟩ := stops (avoid q hq onq)
    rw [← onRay_unique (sub hq) onq, onRay_unique (sub hq) (interior_subset hv)]
    exact hv
  have cl := closure_minimal (interior_subset : interior (onRay K t n) ⊆ _)
    (onRay_closed K t n)
  exact (conn.subset_of_closure_inter_subset isOpen_interior
    ⟨x,hx,inside x hx hit⟩ (fun q hq => inside q hq.2 (cl hq.1))).trans interior_subset

theorem Window.changing_point (w : Window K t I) : (I ∩ changes K t).Nonempty := by
  obtain ⟨x,hx⟩ := w.nonempty
  by_contra no
  have s := same_ray w.conn w.sub hx (on_self K t x)
    (fun q hq _ m => no ⟨q,hq,m⟩)
  obtain ⟨u,hu,miss⟩ := w.turn (ray K t x)
  exact miss (s hu)

theorem Window.capture (w : Window K t I) (hx : x ∈ I) :
    ∃ y ∈ I ∩ changes K t, y ∈ onRay K t (ray K t x) := by
  by_contra! no
  have s := same_ray w.conn w.sub hx (on_self K t x)
    (fun q hq m v => no q ⟨hq,v⟩ m)
  obtain ⟨u,hu,miss⟩ := w.turn (ray K t x)
  exact miss (s hu)

theorem Window.turn_changes (w : Window K t I) : Turns K t (I ∩ changes K t) := by
  intro n
  obtain ⟨x,hx,miss⟩ := w.turn n
  obtain ⟨y,hy,h⟩ := w.capture hx
  refine ⟨y,hy,?_⟩
  intro hit
  apply miss
  change x ∈ onRay K t n
  rw [← onRay_unique (w.sub hy.1) (show y ∈ onRay K t n from hit),
    onRay_unique (w.sub hy.1) h]
  exact on_self K t x

theorem Window.line_interval (w : Window K t I) {A v : Space}
    (along : ∀ u ∈ I ∩ changes K t, K.curve u ∈ axisLine A v) :
    K.curve t ∉ axisLine A v ∧
      ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ I ∧ ∀ u ∈ Ioo a b, K.curve u ∈ axisLine A v := by
  obtain ⟨x,hx⟩ := w.changing_point
  have ne : K.curve t ∉ axisLine A v := by
    intro incl
    have same := chord_line incl (along x hx)
      (knot_distinct K (w.sub hx.1).1 (w.sub hx.1).2)
    obtain ⟨z,hz,miss⟩ := w.turn_changes (K.curve x - K.curve t)
    rw [same] at miss
    exact miss (along z hz)
  obtain ⟨y,hy,miss⟩ := w.turn_changes (ray K t x)
  have diff : x ≠ y := by rintro rfl; exact miss (on_self K t x)
  suffices step : ∀ a ∈ I ∩ changes K t, ∀ b ∈ I ∩ changes K t, a < b →
      ∀ u ∈ Ioo a b, K.curve u ∈ axisLine A v by
    rcases diff.lt_or_gt with xy|yx
    · exact ⟨ne,x,y,xy,Ioo_subset_Icc_self.trans (w.conn.ordConnected.out hx.1 hy.1),
        step x hx y hy xy⟩
    · exact ⟨ne,y,x,yx,Ioo_subset_Icc_self.trans (w.conn.ordConnected.out hy.1 hx.1),
        step y hy x hx yx⟩
  intro a ha b hb _ u hu
  by_contra bad
  have off : u ∉ changes K t :=
    fun h => bad (along u ⟨w.conn.ordConnected.out ha.1 hb.1 (Ioo_subset_Icc_self hu),h⟩)
  have look (J : Set ℝ) (conn : IsPreconnected J) (sub : J ⊆ I) (huJ : u ∈ J)
      (point : (J ∩ changes K t).Nonempty) :
      ∃ q ∈ J ∩ changes K t, q ∈ onRay K t (ray K t u) := by
    by_contra! no
    have s := same_ray conn (sub.trans w.sub) huJ (on_self K t u)
      (fun q hq m g => no q ⟨hq,g⟩ m)
    obtain ⟨q,hq⟩ := point
    exact no q hq (s hq.1)
  have left : Icc a u ⊆ I :=
    w.conn.ordConnected.out ha.1 (w.conn.ordConnected.out ha.1 hb.1 (Ioo_subset_Icc_self hu))
  have right : Icc u b ⊆ I :=
    w.conn.ordConnected.out (left (right_mem_Icc.mpr hu.1.le)) hb.1
  obtain ⟨c,⟨hc,gc⟩,rc⟩ := look _ isPreconnected_Icc left (right_mem_Icc.mpr hu.1.le)
    ⟨a,left_mem_Icc.mpr hu.1.le,ha.2⟩
  obtain ⟨d,⟨hd,gd⟩,rd⟩ := look _ isPreconnected_Icc right (left_mem_Icc.mpr hu.2.le)
    ⟨b,right_mem_Icc.mpr hu.2.le,hb.2⟩
  have cd : c ≠ d := by
    intro he
    have h : c = u := le_antisymm hc.2 (he.symm ▸ hd.1)
    exact off (h ▸ gc)
  have knotne := (self_inj K t).ne (w.sub (left hc)) (w.sub (right hd)) cd
  have same := (chord_line (along c ⟨left hc,gc⟩) (along d ⟨right hd,gd⟩) knotne).symm.trans
    (chord_line (show K.curve c ∈ axisLine (K.curve t) (ray K t u) from rc) rd knotne)
  rw [same] at ne
  exact ne (by simp [axisLine])

end
end Tame.View

end
