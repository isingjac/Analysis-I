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

-- Proposition 2.2.5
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
example (a b : Nat) : a + b = 0 → (a = 0 ∧ b = 0) := by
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



-- Lemma 2.2.10
example (a b : Nat) : ∃! b , Nat.succ b = a := by
  sorry

-- Definition 2.2.11
lemma geq_add (a b : Nat) : a ≥ b → ∃c , a = b + c := by
  exact fun a_1 ↦ Nat.exists_eq_add_of_le a_1

-- Proposition 2.2.12
-- (a)
example (a : Nat) : a ≥ a := by
  sorry


-- (b)
example (a b c : Nat) : a ≥ b ∧ b ≥ c → a ≥ c := by
  sorry

-- (c)
example (a b : Nat) : a ≥ b ∧ b ≥ a → a = b := by
  sorry

-- (d)
example (a b c : Nat) : a ≥ b ↔ a + c ≥ b + c := by
  sorry

-- (e)
example (a b : Nat) : a < b ↔ Nat.succ a ≤ b := by
  sorry

-- (f)
--example (a b d : Nat) : a < b ↔ ∃ d where  isPos d ∧  b = a + d := by
--  sorry
