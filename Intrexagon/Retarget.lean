module

public import Intrexagon.Arrange
public import Intrexagon.Transverse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Horizontal
open Placed Filter Topology Set
noncomputable section

def sites (J : Camera) (K : Knot) (p : ℝ) (S : Set ℝ) : Set Pt :=
  {a | ∃ u ∈ S, AtPlane J K p u a.1 a.2}

def tilt (J : Camera) (K : Knot) (p q : ℝ) : Pt :=
  (-J.X (ray K p q),J.L (ray K p q))

def viewers (J : Camera) (K : Knot) (p : ℝ) (S : Set ℝ) : Set Pt :=
  {t | ∃ q ∈ S, signal J K p q = 0 ∧ tilt J K p q = t}

def retarget (J : Camera) (t c d : Pt) : Camera :=
  ⟨J.L,(turn t c-turn t d)⁻¹ • (J.X - turn t d • J.L),J.Y⟩

variable {J : Camera} {K : Knot} {p q u x : ℝ} {t a b c d : Pt} {U A B C D : Set ℝ}

theorem base_mem (J : Camera) (K : Knot) (mem : p ∈ U) : (0,0) ∈ viewers J K p U :=
  ⟨p,mem,by simp [signal,ray],by simp [tilt,ray]⟩

theorem change_origin (K : Knot) (p q u : ℝ) :
    ray K q u = ray K p u - ray K p q := by
  unfold ray; abel

theorem same_signal (ht : signal J K p q = 0) (t c d : Pt) :
    signal (retarget J t c d) K q = signal J K p := by
  funext y
  change J.Y (ray K q y) = J.Y (ray K p y)
  rw [change_origin K p,map_sub,show J.Y (ray K p q) = 0 from ht,sub_zero]

theorem change_mark (ht : signal J K p q = 0) (eq : tilt J K p q = t)
    (on : AtPlane J K p u a.1 a.2) (live : 0 < den t a) (c d : Pt) :
    AtPlane (retarget J t c d) K q u (relative t c d a) (height t a) := by
  have e₁ : t.1 = -J.X (ray K p q) := (congrArg Prod.fst eq).symm
  have e₂ : t.2 = J.L (ray K p q) := (congrArg Prod.snd eq).symm
  have l : height t a * J.L (ray K q u) = 1 := by
    rw [change_origin K p,map_sub,← e₂]
    unfold height
    rw [div_mul_eq_mul_div,div_eq_iff live.ne']
    unfold den
    linarith only [on.denom]
  have h : height t a * J.X (ray K q u) = turn t a := by
    rw [change_origin K p,map_sub,sub_eq_add_neg,← e₁]
    unfold height turn num
    rw [div_mul_eq_mul_div,mul_add,on.horiz,mul_comm a.2]
  refine ⟨div_pos on.height live,l,?_,?_⟩
  · simp [retarget]
    unfold relative
    rw [mul_left_comm,mul_sub,h,mul_left_comm (height t a),l,mul_one,div_eq_inv_mul]
  · rw [same_signal ht]
    exact on.level

def Achieved (J : Camera) (K : Knot) (p : ℝ) (U A B C D : Set ℝ) : Prop :=
  ∃ (J' : Camera) (q : ℝ), q ∈ U ∧ signal J' K q = signal J K p ∧
  ∃ i ∈ A, ∃ j ∈ B, ∃ k ∈ C, ∃ l ∈ D,
  ∃ θ ρ w x y z, Setup θ ρ w x y z ∧ AtPlane J' K q i ρ w ∧ AtPlane J' K q j θ x ∧
    AtPlane J' K q k 1 y ∧ AtPlane J' K q l 0 z

theorem Solved.achieved (h : Solved (viewers J K p U)
    (sites J K p A) (sites J K p B) (sites J K p C) (sites J K p D)) :
    Achieved J K p U A B C D := by
  obtain ⟨t,⟨q,qu,qt,eq⟩,a,⟨i,ia,ai⟩,b,⟨j,jb,bj⟩,c,⟨k,kc,ck⟩,d,⟨l,ld,dl⟩,ok⟩ := h
  obtain ⟨db,ba,ac⟩ := ok.toOrder.chain
  have dc := sub_pos.mpr ((db.trans ba).trans ac)
  refine ⟨retarget J t c d,q,qu,same_signal qt t c d,i,ia,j,jb,k,kc,l,ld,
    _,_,_,_,_,_,ok.setup,change_mark qt eq ai ok.pa c d,change_mark qt eq bj ok.pb c d,?_,?_⟩
  · simpa [relative,div_self dc.ne'] using change_mark qt eq ck ok.pc c d
  · simpa [relative] using change_mark qt eq dl ok.pd c d

def Cyclic (A B C D U : Set ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ D, ∀ q ∈ U, i < j ∧ j < k ∧ k < l ∧ l < q ∧ q < i+1

def Between (B C : Set ℝ) (x : ℝ) := ∀ j ∈ B, ∀ k ∈ C, j < x ∧ x < k

theorem Achieved.first (h : Achieved J K p U A B C D) (ord : Cyclic A B C D U)
    (atX : Between B C x) (pos : 0 < signal J K p x)
    (av : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ D, Available₁ (signal J K p) i j k l) :
    Minor.HasCertificate K := by
  obtain ⟨J',q,qu,eq,i,ia,j,jb,k,kc,l,ld,good⟩ := h
  obtain ⟨ij,jk,kl,lq,qi⟩ := ord i ia j jb k kc l ld q qu
  have pl : Placement J' K i j k l q := ⟨ij,jk,kl,lq,qi,good⟩
  exact pl.first (by rw [eq]; exact av i ia j jb k kc l ld)
    (atX j jb k kc).1 (atX j jb k kc).2 (by rwa [eq])

theorem Achieved.second (h : Achieved J K p U A B C D) (ord : Cyclic A B C D U)
    (atX : Between A B x) (pos : 0 < signal J K p x)
    (av : ∀ i ∈ A, ∀ j ∈ B, ∀ k ∈ C, ∀ l ∈ D, Available₂ (signal J K p) i j k l) :
    Minor.HasCertificate K := by
  obtain ⟨J',q,qu,eq,i,ia,j,jb,k,kc,l,ld,good⟩ := h
  obtain ⟨ij,jk,kl,lq,qi⟩ := ord i ia j jb k kc l ld q qu
  have pl : Placement J' K i j k l q := ⟨ij,jk,kl,lq,qi,good⟩
  exact pl.second (by rw [eq]; exact av i ia j jb k kc l ld)
    (atX i ia j jb).1 (atX i ia j jb).2 (by rwa [eq])

end
end Tame.Horizontal

end
