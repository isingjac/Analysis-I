module

import Mathlib
/-!
Chapter 2 in Terrance Tao's Analysis I
-/

-------------------------------
-- 2.1 Peano Axioms
-------------------------------

-- Axiom 2.3
theorem zero_ne_succ (n : Nat) : Nat.succ n ≠ 0 := by
  intro h
  cases h

-- Axiom 2.4
theorem succ_inj (n m : Nat) : Nat.succ n = Nat.succ m → n = m := by
  intro h
  rw [Nat.succ_inj] at h
  rw [h]

-- Proposition 2.1.6
lemma my_four_ne_zero : 4 ≠ 0 := by
  have h : 4 = Nat.succ 3 := by
    rfl
  rw [h]
  apply zero_ne_succ

-- Proposition 2.1.8
example : 6 ≠ 2 := by
  intro h
  have h6 : 6 = Nat.succ 5 := by
    rfl
  have h2 : 2 = Nat.succ 1 := by
    rfl
  rw [h6, h2] at h
  apply succ_inj at h
  have h5 : 5 = Nat.succ 4 := by
    rfl
  have h1 : 1 = Nat.succ 0 := by
    rfl
  rw [h5, h1] at h
  apply succ_inj at h
  apply my_four_ne_zero at h
  exact h



-------------------------------
-- 2.2 Addition
-------------------------------

-- Definition 2.2.1
lemma my_zero_add (n : Nat) : 0 + n = n := by
  apply zero_add

lemma my_succ_add (n m : Nat) : Nat.succ n + m = Nat.succ (n + m) := by
  apply Nat.succ_add

lemma add_one_succ (n : Nat) : n + 1 = Nat.succ n := by
  induction n with
  | zero =>
    rw [my_zero_add]
  | succ n h =>
    rw [h]

-- Lemma 2.2.2
lemma my_add_zero (n : Nat) : n + 0 = n := by
  induction n with
  | zero => rfl
  | succ n h => rw [add_one_succ] --should follow by rw [my_succ_add, h] idk why lean auto solves

-- Lemma 2.2.3
lemma my_add_succ (n m : Nat) : n + Nat.succ m = Nat.succ (n+m) := by
  induction n with
  | zero => repeat rw [my_zero_add]
  | succ n h =>
    rw [add_one_succ, my_succ_add, h, my_succ_add]

-- Proposition 2.2.4
lemma my_add_comm (n m : Nat) : n + m = m + n := by
  induction n with
  | zero => rw [zero_add, add_zero]
  | succ n h => rw [add_one_succ, my_succ_add, my_add_succ, h]

-- Proposition 2.2.5 & Exercise 2.2.1
lemma my_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => repeat rw [my_add_zero]
  | succ n h => rw [add_one_succ, my_add_succ, h, my_add_succ, my_add_succ]

-- Proposition 2.2.6
lemma my_add_left_cancel (a b c : Nat) : a + b = a + c → b = c := by
  intro h
  induction a with
  | zero =>
    rw [my_zero_add, my_zero_add] at h
    exact h
  | succ n h1 =>
    rw [add_one_succ] at h
    rw [my_succ_add, my_succ_add] at h --I used repeat rw and it crashed my pc :(
    apply succ_inj at h
    apply h1 at h
    exact h

-- Definition 2.2.7
def isPos (n : Nat) : Bool :=
  n ≠ 0

-- Proposition 2.2.8
lemma pos_add_pos (n m : Nat) : n ≠ 0 → n+m ≠ 0 := by
  intro h
  induction m with
  | zero =>
    rw [add_zero]
    exact h
  | succ l h1 =>
    rw [add_one_succ, my_add_succ]
    apply zero_ne_succ

-- Corollary 2.2.9
lemma my_add_eq_zero (a b : Nat) : a + b = 0 → (a = 0 ∧ b = 0) := by
  contrapose
  intro h
  push Not
  rw [not_and_or] at h
  have h1 (x y : Nat): ¬x = 0 → x + y ≠ 0 := by
    intro h2
    induction y with
    | zero =>
      rw [add_zero]
      push Not at h2
      exact h2
    | succ n h3 =>
      rw [add_one_succ, my_add_succ]
      apply zero_ne_succ
  rcases h with ha | hb
  · apply h1 a b at ha
    exact ha
  · rw [my_add_comm]
    apply h1 b a at hb
    exact hb



-- Lemma 2.2.10 & Exercise 2.2.2
lemma ne_zero_then_succ (a : Nat) : a ≠ 0 → ∃! b , Nat.succ b = a := by
  intro h
  cases a with
  | zero => contradiction
  | succ n =>
    rw [add_one_succ]
    rw [add_one_succ] at h
    refine ⟨n, ?_, ?_⟩
    · rfl
    · intro y hy
      apply succ_inj at hy
      exact hy

-- Definition 2.2.11
instance : LE Nat where
  le b a := ∃ c : Nat, a = b + c

instance : LT Nat where
  --lt b a := b ≤ a ∧ b ≠ a
  lt b a := ∃ c : Nat, a = b + Nat.succ c

-- Proposition 2.2.12 & Exercise 2.2.3
-- (a)
lemma le_self (a : Nat) : a ≤ a := by
  use 0
  rw [add_zero]

-- (b)
example (a b c : Nat) : a ≤ b ∧ b ≤ c → a ≤ c := by
  intro h
  rcases h with ⟨ha , hb⟩
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  rw [hx] at hy
  use x+y
  rw [hy, ← add_assoc]

-- (c)
example (a b : Nat) : a ≤ b ∧ b ≤ a → a = b := by
  intro h
  rcases h with ⟨ha, hb⟩
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  rw [hx, add_assoc]at hy
  nth_rewrite 1 [← my_add_zero a] at hy
  apply my_add_left_cancel at hy
  symm at hy
  apply my_add_eq_zero at hy
  rcases hy with ⟨hy1, hy2⟩
  rw [hy1, my_add_zero] at hx
  symm
  exact hx

-- (d)
example (a b c : Nat) : a ≤ b ↔ a + c ≤ b + c := by
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := h1
    use x
    rw [hx, my_add_assoc, my_add_comm x c, ← my_add_assoc]
  · intro h2
    obtain ⟨y, hy⟩ := h2
    rw [my_add_comm b c, my_add_comm a c, my_add_assoc] at hy
    apply my_add_left_cancel at hy
    use y

-- (e)
example (a b : Nat) : a < b ↔ Nat.succ a ≤ b := by
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := h1
    use x
    rw [hx, my_add_succ, my_succ_add]
  · intro h2
    obtain ⟨y, hy⟩ := h2
    use y
    rw [hy, my_add_succ, my_succ_add]

-- (f)
example (a b : Nat) : a < b ↔ ∃ d, d ≠ 0 ∧  b = a + d := by
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := h1
    use x+1
    constructor
    · rw [add_one_succ]
      apply zero_ne_succ
    · rw [hx, add_one_succ]
  · intro h2
    obtain ⟨y, hy⟩ := h2
    rcases hy with ⟨h2x, h2y⟩
    apply ne_zero_then_succ at h2x
    obtain ⟨z, hz⟩ := h2x
    obtain ⟨hz1, hz2⟩ := hz
    symm at hz1
    rw [hz1] at h2y
    use z

-------------------------------
-- 2.3 Multiplication
-------------------------------
