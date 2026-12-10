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
lemma lt_succ_le (a b : Nat) : a < b ↔ Nat.succ a ≤ b := by
  constructor
  · intro h1
    obtain ⟨x, hx⟩ := h1
    use x
    rw [hx, my_add_succ, my_succ_add]
  · intro h2
    obtain ⟨y, hy⟩ := h2
    use y
    rw [hy, my_add_succ, my_succ_add]

-- (f) just realized this proof is circular because def 2.2.11 is wrong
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

-- Proposition 2.2.13
example (a b : Nat)  :
  ((a < b) ∧ ¬(a = b) ∧ ¬(a > b)) ∨
  (¬(a < b) ∧ (a = b) ∧ ¬(a > b)) ∨
  (¬(a < b) ∧ ¬(a = b) ∧ (a > b)) := by
  cases a with
  | zero =>
    cases b with
    |zero =>
      --a = 0 and b = 0 then a = b
      right
      left
      constructor
      · intro h1
        obtain ⟨a, h1a⟩ := h1
        rw [my_zero_add] at h1a
        symm at h1a
        apply zero_ne_succ at h1a
        exact h1a
      · constructor
        · trivial
        · intro h2
          obtain ⟨a, h2a⟩ := h2
          rw [my_zero_add] at h2a
          symm at h2a
          apply zero_ne_succ at h2a
          exact h2a
    |succ bn =>
      --a=0 and b = succ n aka b ≠ 0 so a < b
      left
      rw [add_one_succ]
      constructor
      · use bn
        rw [zero_add]
      · constructor
        · intro h3
          symm at h3
          apply zero_ne_succ at h3
          exact h3
        · intro h4
          obtain ⟨a, h4a⟩ := h4
          rw [my_add_succ] at h4a
          symm at h4a
          apply zero_ne_succ at h4a
          exact h4a
  |succ an=>
    induction b with
    |zero =>
      --a = succ n aka a≠0 and b = 0 then a > b
      right
      right
      rw [add_one_succ]
      constructor
      · intro h5
        obtain ⟨a, h5a⟩ := h5
        rw [my_add_succ] at h5a
        symm at h5a
        apply zero_ne_succ at h5a
        exact h5a
      · constructor
        · intro h6
          apply zero_ne_succ at h6
          exact h6
        · use an
          rw [my_zero_add]
    |succ bn hbn=>
      --a ≠ zero and b ≠ 0 then any of the three could be true for b+1
      rw [add_one_succ, add_one_succ]
      rw [add_one_succ] at hbn
      rcases hbn with hbn1 | hbn2 | hbn3
      --Suppose succ an < bn then succ an < succ bn
      rcases hbn1 with ⟨hbn1a, hbn1b, hbn1c⟩
      left
      constructor
      --Prove a<b
      · obtain ⟨bm, hbm⟩ := hbn1a
        use bm.succ
        rw [my_succ_add, hbm, my_succ_add]
        trivial
      · constructor
        --Prove a=b is false
        · intro h7
          obtain ⟨bm, h7bm⟩ := hbn1a
          rw [h7bm, ← my_add_succ] at h7
          nth_rewrite 1 [← my_add_zero an.succ] at h7
          apply my_add_left_cancel at h7
          symm at h7
          apply zero_ne_succ at h7
          exact h7
        --Prove a>b is false
        · intro h8
          obtain ⟨bm, h8bm⟩ := hbn1a
          rw [h8bm] at h8
          obtain ⟨bl, h8bl⟩ := h8
          nth_rewrite 1 [← my_add_zero an.succ] at h8bl
          rw [← my_add_succ, add_assoc, my_add_succ] at h8bl
          apply my_add_left_cancel at h8bl
          symm at h8bl
          apply zero_ne_succ at h8bl
          exact h8bl
      --Suppose succ an = bn then succ an < succ bn
      rcases hbn2 with ⟨hbn2a, hbn2b, hbn2c⟩
      left
      constructor
      --Prove a<b
      · use 0
        rw [my_add_succ, my_add_zero, add_one_succ, hbn2b]
      · constructor
        --Prove a=b false
        · intro h9
          rw [← my_add_zero an.succ, hbn2b, ←add_one_succ] at h9
          apply add_left_cancel at h9
          symm at h9
          apply zero_ne_succ at h9
          exact h9
        --Prove a>b false
        · intro h10
          obtain ⟨bm, h10bm⟩ := h10
          rw [← my_add_zero an.succ,hbn2b, ← add_one_succ, add_assoc, my_add_succ] at h10bm
          apply add_left_cancel at h10bm
          symm at h10bm
          apply zero_ne_succ at h10bm
          exact h10bm
      --Suppose succ an>bn then succ an >= bn
      rcases hbn3 with ⟨hbn3a, hbn3b, hbn3c⟩
      right
      right
      constructor
      --Prove an > bn
      · intro h11
        obtain ⟨am, h11am⟩ := h11
        obtain ⟨bm, h11bm⟩ := hbn3c
        rw [← my_add_zero an.succ,my_add_succ, ← my_succ_add, h11am, add_assoc] at h11bm
        apply add_left_cancel at h11bm
        rw [my_succ_add] at h11bm
        symm at h11bm
        apply zero_ne_succ at h11bm
        exact h11bm
      · constructor
        · intro h12
          obtain ⟨am, h12am⟩ := hbn3c
          sorry

        · sorry






















-------------------------------
-- 2.3 Multiplication
-------------------------------
