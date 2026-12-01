import Mathlib
/-!
Chapter 2 in Terrance Tao's Analysis I
-/

-------------------------------
-- 2.1 Peano Axioms
-------------------------------

-- Axiom 2.3
theorem zero_ne_succ (n : Nat) : Nat.succ n ≠ Nat.zero := by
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

-- Lemma 2.2.2
lemma my_add_zero (n : Nat) : n + 0 = n := by
  sorry

-- Lemma 2.2.3
lemma my_add_succ (n m : Nat) : n + Nat.succ m = Nat.succ (n+m) := by
  sorry

-- Proposition 2.2.4
lemma my_add_comm (n m : Nat) : n + m = m + n := by
  sorry

-- Proposition 2.2.5
lemma my_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  sorry

-- Proposition 2.2.6
lemma my_add_left_cancel (a b c : Nat) : a + b = a + c → b = c := by
  sorry

def isPos (n : Nat) : Prop :=
  n ≠ 0
