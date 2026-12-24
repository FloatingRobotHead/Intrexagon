module

public import Init

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Tame.Winding
variable {W : Int → Prop}

def Total (W : Int → Prop) (n : Int) : Prop :=
  ∃ l : List Int, (∀ i ∈ l, W i) ∧ l.sum = n

theorem zero : Total W 0 := ⟨[],by simp, rfl⟩

theorem single {a : Int} (h : W a) : Total W a := by
  refine ⟨[a], ?_, by simp⟩
  intro i hi
  have : i = a := by simpa using hi
  exact this.symm ▸ h

theorem append {a b : Int} (ha : Total W a) (hb : Total W b) : Total W (a+b) := by
  obtain ⟨l,hl,rfl⟩ := ha
  obtain ⟨r,hr,rfl⟩ := hb
  refine ⟨l ++ r, ?_, ?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (hl i) (hr i)
  · clear hl
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

theorem reverse (sym : ∀ n, W n → W (-n)) {a : Int} (ha : Total W a) : Total W (-a) := by
  obtain ⟨l,hl,rfl⟩ := ha
  induction l with
  | nil => simpa using (zero (W := W))
  | cons x l ih =>
    have u := single (sym x (hl x (by simp)))
    have v := ih (fun i hi => hl i (List.mem_cons_of_mem x hi))
    rw [List.sum_cons, show -(x+l.sum) = -x + -l.sum by omega]
    exact append u v

theorem repeatNat {a : Int} (h : Total W a) (n : Nat) : Total W (a * n) := by
  induction n with
  | zero => simpa using (zero (W := W))
  | succ n ih =>
    rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
    exact append ih h

theorem repeatInt (sym : ∀ n, W n → W (-n)) {a : Int} (h : Total W a)
    (n : Int) : Total W (a * n) := by
  cases n with
  | ofNat n => exact repeatNat h n
  | negSucc n =>
    rw [Int.negSucc_eq,Int.mul_neg]
    exact reverse sym (repeatNat h (n+1))

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ m : Nat, P m ∧ ∀ k, P k → m ≤ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases sm : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := sm
      exact ih k lt hk
    exact ⟨n,h,fun k hk => Nat.le_of_not_lt (fun lt => sm ⟨k,lt,hk⟩)⟩

theorem common_divisor (sym : ∀ n, W n → W (-n)) (no : ¬ Total W 1) :
    ∃ d : Int, 2 ≤ d ∧ ∀ n, W n → d ∣ n := by
  by_cases pos : ∃ a, 0 < a ∧ Total W a
  · obtain ⟨a,ap,ha⟩ := pos
    let P (k : Nat) := 0 < k ∧ Total W (k : Int)
    obtain ⟨m,⟨mp,hm⟩,min⟩ := least P a.toNat
      ⟨by omega, by rw [Int.toNat_of_nonneg (by omega)]; exact ha⟩
    have ne : (m : Int) ≠ 1 := fun e => no (e ▸ hm)
    refine ⟨m,by omega,?_⟩
    intro n hn
    have hp : 0 < (m : Int) := by omega
    have hr : Total W (n % m) := by
      rw [Int.emod_def, Int.sub_eq_add_neg]
      exact append (single hn) (reverse sym (repeatInt sym hm _))
    have lo := Int.emod_nonneg n (Int.ne_of_gt hp)
    have hi := Int.emod_lt_of_pos n hp
    apply Int.dvd_iff_emod_eq_zero.mpr
    apply Classical.byContradiction
    intro h
    have hmin := min (n % (m : Int)).toNat
      ⟨by omega,by rw [Int.toNat_of_nonneg lo]; exact hr⟩
    omega
  refine ⟨2,by decide,?_⟩
  intro n hn
  have x : ¬ 0 < n := fun h => pos ⟨n,h,single hn⟩
  have y : ¬ 0 < -n := fun h => pos ⟨-n,h,single (sym n hn)⟩
  exact ⟨0,by omega⟩

end Tame.Winding

namespace Tame.Winding

structure Strip (X : Type _) where
  shift : Int → X → X
  id : ∀ p, shift 0 p = p
  add : ∀ i j p, shift i (shift j p) = shift (j+i) p
  J : X → X → Prop
  refl : ∀ x, J x x
  symm : ∀ {x y}, J x y → J y x
  trans : ∀ {x y z}, J x y → J y z → J x z
  move : ∀ i {x y}, J x y → J (shift i x) (shift i y)

namespace Strip
variable {X : Type _} (S : Strip X)

def wind (n : Int) : Prop := n ≠ 0 ∧ ∃ x, S.J x (S.shift n x)

def HasLabels (d : Int) : Prop :=
  ∃ k : X → Int, (∀ x, k (S.shift 1 x) % d = (k x + 1) % d) ∧
    ∀ x y, S.J x y → k x % d = k y % d

theorem labels_of_divisor {d : Int} (div : ∀ n, S.wind n → d ∣ n) : S.HasLabels d := by
  have unique {p q i j} (u : S.J (S.shift i p) q) (v : S.J (S.shift j p) q) :
      i % d = j % d := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    by_cases e : i - j = 0
    · rw [e,Int.zero_emod]
    apply Int.dvd_iff_emod_eq_zero.mp
    apply div
    refine ⟨e,S.shift j p,?_⟩
    rw [S.add,show j+(i-j) = i by omega]
    exact S.trans v (S.symm u)
  let orbit (p : X) := fun x => ∃ i, S.J (S.shift i x) p
  have exists_rep (p) : ∃ x, orbit p x := ⟨p,0,by rw [S.id]; exact S.refl p⟩
  let rep (p) := Classical.choose (exists_rep p)
  have same {p q} (e : orbit p = orbit q) : rep p = rep q := by
    let select (a : {f : X → Prop // ∃ x, f x}) := Classical.choose a.property
    exact congrArg select (show (⟨orbit p,exists_rep p⟩ : {f : X → Prop // ∃ x, f x}) =
      ⟨orbit q,exists_rep q⟩ from Subtype.ext e)
  have reach (p) : ∃ i, S.J (S.shift i (rep p)) p := Classical.choose_spec (exists_rep p)
  let k (p) := Classical.choose (reach p)
  have hk (p) : S.J (S.shift (k p) (rep p)) p := Classical.choose_spec (reach p)
  refine ⟨k,?_,?_⟩
  · intro p
    have eq : rep (S.shift 1 p) = rep p := by
      apply same
      funext x
      apply propext
      constructor
      · rintro ⟨i,hi⟩
        have g := S.move (-1) hi
        rw [S.add,S.add,show (1 : Int)+ -1 = 0 by decide,S.id] at g
        exact ⟨_,g⟩
      · rintro ⟨i,hi⟩
        exact ⟨i+1,by rw [← S.add]; exact S.move 1 hi⟩
    have u := hk (S.shift 1 p)
    rw [eq] at u
    have v := S.move 1 (hk p)
    rw [S.add] at v
    exact unique u v
  · intro p q hpq
    have eq : rep p = rep q := by
      apply same
      funext x
      apply propext
      exact ⟨fun ⟨i,hi⟩ => ⟨i,S.trans hi hpq⟩,fun ⟨i,hi⟩ => ⟨i,S.trans hi (S.symm hpq)⟩⟩
    have u := S.trans (hk p) hpq
    rw [eq] at u
    exact unique u (hk q)

end Strip
end Tame.Winding

end
