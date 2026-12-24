module

public import Intrexagon.Placed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Horizontal
open Set Filter Topology
noncomputable section

abbrev Pt := ℝ × ℝ
def den (t a : Pt) := 1 - t.2 * a.2
def num (t a : Pt) := a.1 + t.1 * a.2
def turn (t a : Pt) := num t a / den t a
def height (t a : Pt) := a.2 / den t a
def area (c d a : Pt) := (c.1-d.1)*(a.2-d.2) - (a.1-d.1)*(c.2-d.2)
def precedes (t a b : Pt) := num t a * den t b < num t b * den t a

structure Order (t a b c d : Pt) : Prop where
  pa : 0 < den t a
  pb : 0 < den t b
  pc : 0 < den t c
  pd : 0 < den t d
  db : precedes t d b
  ba : precedes t b a
  ac : precedes t a c

structure Good (t a b c d : Pt) : Prop extends Order t a b c d where
  low : area c d a < 0
  high : 0 < area c d b

def Solved (V A B C D : Set Pt) := ∃ t ∈ V, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, ∃ d ∈ D, Good t a b c d

structure Pivot (V : Set Pt) : Prop where
  initial : (0,0) ∈ V
  right : ∀ U ∈ 𝓝 (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ e ∈ U, (s,e) ∈ V

def Movable (A : Set Pt) (a : Pt) :=
  (∃ᶠ y in 𝓝 a, y ∈ A ∧ y.1 < a.1) ∧ (∃ᶠ y in 𝓝 a, y ∈ A ∧ a.1 < y.1)

def rich (p q r s : Prop) := (p ∧ q ∧ r) ∨ (p ∧ q ∧ s) ∨ (p ∧ r ∧ s) ∨ (q ∧ r ∧ s)

variable {a b c d t : Pt}

theorem Order.chain (h : Order t a b c d) :
    turn t d < turn t b ∧ turn t b < turn t a ∧ turn t a < turn t c :=
  ⟨(div_lt_div_iff₀ h.pd h.pb).mpr h.db,(div_lt_div_iff₀ h.pb h.pa).mpr h.ba,
    (div_lt_div_iff₀ h.pa h.pc).mpr h.ac⟩

@[simp] theorem at_origin (a b c d : Pt) :
    Order (0,0) a b c d ↔ d.1 < b.1 ∧ b.1 < a.1 ∧ a.1 < c.1 := by
  constructor
  · intro h
    simpa [turn,num,den] using h.chain
  · rintro ⟨x,y,z⟩
    constructor <;> simp [den,num,precedes,x,y,z]

theorem transform (pc : 0 < den t c) (pd : 0 < den t d) (pa : 0 < den t a) :
    area (turn t c,height t c) (turn t d,height t d) (turn t a,height t a) =
      area c d a / (den t c * den t d * den t a) := by
  unfold area turn height
  dsimp only
  field_simp
  unfold den num
  ring

def relative (t c d a : Pt) := (turn t a-turn t d)/(turn t c-turn t d)

theorem Good.setup (h : Good t a b c d) :
    Placed.Setup (relative t c d b) (relative t c d a)
      (height t a) (height t b) (height t c) (height t d) := by
  obtain ⟨db,ba,ac⟩ := h.toOrder.chain
  have cd := sub_pos.mpr ((db.trans ba).trans ac)
  have lo := (transform h.pc h.pd h.pa).trans_lt
    (div_neg_of_neg_of_pos h.low (mul_pos (mul_pos h.pc h.pd) h.pa))
  have hi := (transform h.pc h.pd h.pb).trans_gt
    (div_pos h.high (mul_pos (mul_pos h.pc h.pd) h.pb))
  simp only [area] at lo hi
  unfold relative
  constructor
  · exact div_pos (sub_pos.mpr db) cd
  · exact (div_lt_div_iff_of_pos_right cd).mpr (by linarith only [ba])
  · exact (div_lt_one cd).mpr (by linarith only [ac])
  · unfold Placed.interp
    field_simp
    linarith only [hi]
  · unfold Placed.interp
    field_simp
    linarith only [lo]

section
variable {ι : Type} {l : Filter ι} {t' a' b' c' d' : ι → Pt}

theorem area_lim (cc : Tendsto c' l (𝓝 c)) (cd : Tendsto d' l (𝓝 d))
    (ca : Tendsto a' l (𝓝 a)) :
    Tendsto (fun i => area (c' i) (d' i) (a' i)) l (𝓝 (area c d a)) :=
  ((cc.fst_nhds.sub cd.fst_nhds).mul (ca.snd_nhds.sub cd.snd_nhds)).sub
    ((ca.fst_nhds.sub cd.fst_nhds).mul (cc.snd_nhds.sub cd.snd_nhds))

theorem Order.lim (h : Order t a b c d)
    (ct : Tendsto t' l (𝓝 t)) (ca : Tendsto a' l (𝓝 a)) (cb : Tendsto b' l (𝓝 b))
    (cc : Tendsto c' l (𝓝 c)) (cd : Tendsto d' l (𝓝 d)) :
    ∀ᶠ i in l, Order (t' i) (a' i) (b' i) (c' i) (d' i) := by
  have dn {x : Pt} {u : ι → Pt} (e : Tendsto u l (𝓝 x)) :
      Tendsto (fun i => den (t' i) (u i)) l (𝓝 (den t x)) :=
    tendsto_const_nhds.sub (ct.snd_nhds.mul e.snd_nhds)
  have nm {x : Pt} {u : ι → Pt} (e : Tendsto u l (𝓝 x)) :
      Tendsto (fun i => num (t' i) (u i)) l (𝓝 (num t x)) :=
    e.fst_nhds.add (ct.fst_nhds.mul e.snd_nhds)
  filter_upwards [(dn ca).eventually (lt_mem_nhds h.pa),(dn cb).eventually (lt_mem_nhds h.pb),
    (dn cc).eventually (lt_mem_nhds h.pc),(dn cd).eventually (lt_mem_nhds h.pd),
    ((nm cd).mul (dn cb)).eventually_lt ((nm cb).mul (dn cd)) h.db,
    ((nm cb).mul (dn ca)).eventually_lt ((nm ca).mul (dn cb)) h.ba,
    ((nm ca).mul (dn cc)).eventually_lt ((nm cc).mul (dn ca)) h.ac] with i p q r s x y z
  exact ⟨p,q,r,s,x,y,z⟩

end
end
end Tame.Horizontal

end
