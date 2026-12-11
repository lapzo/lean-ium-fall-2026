/-!
# Seminar 5
Propositional equality
-/

/- Mutual inductive types -/

mutual
  inductive Even : Nat → Prop where
  | zero : Even 0
  | succ : (n : Nat) → Odd n → Even (n + 1)

  inductive Odd : Nat → Prop where
  | succ : (n : Nat) → Even n → Odd (n + 1)
end

#check Even.rec
#check Odd.rec

example {n : Nat} (h : Even n) : Even (n + 2) :=
  Even.succ (n + 1) (Odd.succ n h)

/- Equality -/

inductive Eq' {α : Type} (a : α) : α → Prop where
  | refl : Eq' a a

#check Eq'.casesOn
#check Eq'.rec

theorem Eq'.symm {α : Type} {a b : α} (h : Eq' a b) : Eq' b a :=
  Eq'.rec Eq'.refl h

theorem Eq'.trans {α : Type} {a b c : α} (h₁ : Eq' a b) (h₂ : Eq' b c) : Eq' a c :=
  Eq'.rec h₁ h₂

theorem Eq'.congrArg {α β : Type} {a₁ a₂ : α}
    (f : α → β) (h : Eq' a₁ a₂) : Eq' (f a₁) (f a₂) :=
  Eq'.rec Eq'.refl h

#print Eq
#check rfl
#check (0 = 0)
#check (0 = 1)

example : 2 + 2 = 4 := rfl
example (n : Nat) : n + 0 = n := rfl
-- example (n : Nat) : 0 + n = n := rfl

/- rw -/

section rw
  variable (a b c : Nat) (f : Nat → Nat)

  example (h₁ : f 0 = 0) (h₂ : a = 0) : f a = 0 := by
    rw [h₂]
    rw [h₁]

  example (h₁ : f 0 = 0) (h₂ : a = 0) :
      f a = 0 := by
    rw [h₂, h₁]

  example (p : Nat → Prop) (q : Prop) (h : q → a = b)
          (h' : p b) (hq : q) : p a := by
    rw [h hq]; assumption --rwa [h hq]

  example (h₁ : a = b) (h₂ : f a = 0) : f b = 0 := by
    rw [←h₁, h₂]

  example : a + b + c = a + c + b := by
    rw [Nat.add_assoc, Nat.add_comm b, ← Nat.add_assoc]

  example : a + b + c = a + c + b := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm b]

  example : a + b + c = a + c + b := by
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_comm _ b]

  example : a + b + c = a + c + b := by
    rw?

  example (h : a + 0 = 0) : f a = f 0 := by
    rw [Nat.add_zero] at h
    rw [h] at ⊢

  example : (a + b)^2 = a^2 + 2 * a * b + b^2 := by
    sorry

end rw

/- simp -/
/- https://leanprover-community.gi\thub.io/extras/simp.html -/

section simp
  variable (a b c : Nat)

  -- try this
  -- set_option trace.Meta.Tactic.simp.rewrite true

  example : (a + 0) * (0 + b * 1 + c * 0) = a * b := by
    simp

  example (p : Nat → Prop) (h : p (a * b))
          : p ((a + 0) * (0 + b * 1 + c * 0)) := by
    simp; assumption -- simpa

  example (p : Nat → Prop) (h : p ((a + 0) * (0 + b * 1 + c * 0)))
          : p (a * b) := by
    simp at h; assumption

  example : (a + 0) * (0 + b * 1 + c * 0) = a * b := by
    simp?

  -- try commenting this
  attribute [local simp] Nat.add_comm
  example : a + b = b + a := by simp

  def f (m n : Nat) : Nat :=
    m + n + m

  example {m n : Nat} (h : n = 1) (h' : 0 = m) : (f m n) = n := by
    simp [h, ← h', f]

  /- Simp hygiene -/

  -- Do not use simp in the middle of the proof, use simp only
  example (n m : Nat) (h : n + n = m) : n * 2 + 0 = m := by
    simp
    rw [Nat.mul_two]
    exact h

  -- Use args in "simp normal form" is possible
  example (m n : Nat) (h : m ≤ n) :
    n - m + m = n := by
    simp [h]

  end simp


/- calc mode -/
section calc'
  variable (a b c d e : Nat)

  example
      (h1 : a = b)
      (h2 : b = c + 1)
      (h3 : c = d)
      (h4 : e = 1 + d) :
      a = e :=
    calc
      a = b      := by rw [h1]
      _ = c + 1  := by rw [h2]
      _ = d + 1  := by rw [h3]
      _ = 1 + d  := by rw [Nat.add_comm]
      _ = e      := by rw [h4]

  example (h1 : a = b) (h2 : b ≤ c) (h3 : c + 1 < d) : a < d :=
    calc
      a = b     := h1
      _ < b + 1 := Nat.lt_succ_self b
      _ ≤ c + 1 := Nat.succ_le_succ h2
      _ < d     := h3

  example (x y : Int): (x - y) * (x + y) = x^2 - y^2 := by
    grind

end calc'

/- tactics for inductive types -/

section induction

  -- cases
  example (a : Nat) (h : a ≠ 0) : a.succ.pred = a := by
    cases a
    case zero =>
      apply absurd rfl h
    case succ b =>
      rfl

  theorem Nat.zero_add' (a : Nat) : 0 + a = a := by
    cases a
    case zero => rfl
    case succ a => rw [Nat.add_succ, Nat.zero_add']

  --induction
  theorem Nat.zero_add'' (a : Nat) : 0 + a = a := by
    induction a
    case zero => rfl
    case succ a ih => rw [Nat.add_succ, ih]

  theorem Nat.add_assoc' (a b c : Nat) : a + b + c = a + (b + c) := by
    sorry

  #check Nat.mod.inductionOn
  example (a : Nat) {b : Nat} (h : b > 0) : a % b < b := by
    induction a, b using Nat.mod.inductionOn with
    | ind a b h₁ ih =>
      rw [Nat.mod_eq_sub_mod h₁.2]
      exact ih h
    | base a b h₁ =>
      have : ¬ 0 < b ∨ ¬ b ≤ a := Iff.mp (Decidable.not_and_iff_or_not ..) h₁
      match this with
      | Or.inl h₁ => exact absurd h h₁
      | Or.inr h₁ =>
        have hgt : b > a := Nat.gt_of_not_le h₁
        rwa [← Nat.mod_eq_of_lt hgt] at hgt

  -- injection
  example (a b c: Nat) (h : a.succ.succ = b.succ.succ)
          : a + c = b + c := by
    injection h with h'
    injection h' with h''
    rw [h'']

  example (a b : Nat) (h : a.succ = 0) : b = b + 7 := by
    injection h

  example (a b : Nat) (h : a.succ = 0) : b = b + 7 := by
    contradiction

end induction

/-!
# Exercises
-/
section hw
  -- Define sumTo n k := 1 + ... + n
  def sumTo (n : Nat) : Nat := by
    cases n
    case zero => exact Nat.zero
    case succ m =>
      have hp : Nat := Nat.succ m + sumTo m
      exact hp

  theorem gauss :
      ∀ n : Nat, 2 * sumTo n = n * (n + 1) := by
        intro m
        induction m
        case zero => rw [sumTo]; rfl
        case succ k ih =>
          have h : 2 * sumTo k + 2 * (k + 1) =
            k * (k + 1) + 2 * (k + 1) := by
            rw [ih];
          have h1 : sumTo (Nat.succ k) = Nat.succ k + sumTo k := by
            rw [sumTo];
          have h2 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
            rw[← Nat.add_mul, Nat.mul_comm]
          rw[h1, h2, ←ih, ←Nat.mul_add, Nat.add_comm]




#check Nat.add_mul
#check Nat.mul_add
#check Nat.add_le_add_left

  theorem aux (n : Nat) :
    (n + 5) * (n + 6) ≤ 2 ^ (n + 5) := by
      induction n
      case zero => simp
      case succ m ih =>
        have h : 2 ≤ m + 5 := by
          simp
        have hh : m + 7 ≤ 2 * (m + 5) := by
          rw[Nat.two_mul]; exact Nat.add_le_add_left h (m + 5)
        calc
          (m + 6) * (m + 7) ≤ (m + 6) * (2 * (m + 5)) :=
            Nat.mul_le_mul_left (m + 6) hh
          _ = 2 * ((m + 5) * (m + 6)) := by
            rw[Nat.mul_left_comm (m + 6) 2 (m + 5), Nat.mul_comm (m + 6) (m + 5)]
          _ ≤ 2 * 2^(m + 5) := Nat.mul_le_mul_left 2 ih
          _ = 2^(m + 6) := by
            rw[Nat.pow_succ 2 (m + 5), Nat.mul_comm 2]




#check Nat.two_mul
#check Nat.add_le_add_left
#check Nat.mul_le_mul_left
#check Nat.div_mul_le_self
#check Nat.mul_left_comm
#check Nat.pow_succ
#check Nat.le_trans


  theorem exp_growth :
      ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → n^k ≤ 2^n := by
        intro k
        -- n^k ≤ (2^q)^k ≤ 2^n, so q := floor.(n / (k + 1)), n < (k + 1)(q + 1)
        -- suppose q ≥ k + 1, this implies that n < q(q + 1). We win, if we prove that q(q + 1) ≤ 2^q
        -- this is true for q = 1 and q ≥ 5. N := (k + 1)(k + 5)

        -- What we do. Fix N = (k + 1) * (k + 5), after that we show that
        --  n ≤ (k + 1) (q + 1) < q (q + 1)
        apply Exists.intro ((k + 1) * (k + 5))
        intro n hn
        let q := n / (k + 1)
        have hq : k + 5 ≤ q := by
          apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2
          rw [Nat.mul_comm (k + 5) (k + 1)]
          exact hn
        have hlt : n ≤ (k + 1) * (q + 1) :=
          Nat.le_of_lt (Nat.lt_mul_div_succ n (Nat.succ_pos k))
        have hqk : k + 1 ≤ q := by
          calc
            k + 1 ≤ k + 5 := by
              have h : 1 ≤ 5 := by simp
              exact Nat.add_le_add_left h k
            _ ≤ q := hq
        have hnprod : n ≤ q * (q + 1) := by
          calc
            n ≤ (k + 1) * (q + 1) := hlt
            _ ≤ q * (q + 1) := by exact Nat.mul_le_mul_right (q + 1) hqk
        have h5 : q ≥ 5 := by
          calc
            5 ≤ k + 5 := by exact Nat.le_add_left 5 k
            _ ≤ q := hq
        have hpoly : q * (q + 1) ≤ 2^q := by
          have q_rew : (q - 5) + 5 = q := by exact Nat.sub_add_cancel h5
          rw [←q_rew]
          exact aux (q - 5)
        have hnq : n ≤ 2^q := by
          exact Nat.le_trans hnprod hpoly
        have hqk : q * k ≤ n := by
          calc
            q * k ≤ q * (k + 1) := by exact Nat.le.intro rfl
            _ ≤ n := by exact Nat.div_mul_le_self n (k + 1)
        calc
          n^k ≤ (2^q)^k := by exact Nat.pow_le_pow_left hnq k
          _ = 2^(q * k) := by rw [Nat.pow_mul]
          _ ≤ 2^n := Nat.pow_le_pow_right (by simp) hqk




  -- Might be useful:
  #check Nat.mul_mod_right
  #check Nat.mul_mod
  #check Nat.dvd_of_mod_eq_zero
  #print Nat.dvd_of_mod_eq_zero
  #check Nat.mod_two_eq_zero_or_one
  #check Nat.strongRecOn
  #check Nat.le_div_iff_mul_le

  theorem sqrtTwoStep :
      ∀ a b : Nat, a ^ 2 = 2 * b ^ 2 →
      ∃ c : Nat, a = 2 * c ∧ b ^ 2 = 2 * c ^ 2 := by
        intro a b h
        have ha : a % 2 = 0 := by
          have hsquare : a^2 % 2 = 0 := by
            rw [h]
            exact Nat.mul_mod_right 2 (b ^ 2)
          cases Nat.mod_two_eq_zero_or_one a with
          | inl hev => exact hev
          | inr hodd =>
            have hoddSquare : a ^ 2 % 2 = 1 := by
              rw [Nat.pow_two, Nat.mul_mod, hodd]
            rw [hsquare] at hoddSquare
            contradiction
        have hd : 2 ∣ a := by
          exact Nat.dvd_of_mod_eq_zero ha
        cases hd with
        | intro c hc =>
          apply Exists.intro c
          apply And.intro
          exact hc
          have hbc : 2 * b ^ 2 = 2 * (2 * c ^ 2) := by
            calc
              2 * b ^ 2 = a ^ 2 := h.symm
              _ = (2 * c) ^ 2 := by rw [hc]
              _ = 2 * (2 * c ^ 2) := by
                rw [Nat.mul_pow, ← Nat.mul_assoc]
          exact Nat.eq_of_mul_eq_mul_left (by simp : 0 < 2) hbc



  theorem sqrtTwoIrrational: ∀ a b : Nat, 0 < b → a^2 ≠ 2 * b^2 := by
    intro a b hb h
    let NoSolution (d : Nat) : Prop :=
      ∀ x : Nat, 0 < d → x ^ 2 ≠ 2 * d ^ 2
    have inductionStep (d : Nat)
        (ih : ∀ c : Nat, c < d → NoSolution c) : NoSolution d := by
      intro x hd hx
      cases sqrtTwoStep x d hx with
      | intro c hc =>
        have hdc : d ^ 2 = 2 * c ^ 2 := hc.2
        have hcpos : 0 < c := by
          cases c with
          | zero =>
            simp at hdc
            rw [hdc] at hd
            contradiction
          | succ k => simp
        have hcd : c < d := by
          apply Nat.lt_of_not_ge
          intro hle
          have hsquares : d ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hle 2
          rw [hdc, Nat.mul_comm 2, Nat.mul_two] at hsquares
          have hc1 : 1 ≤ c := hcpos
          have hc2 : 1 ≤ c ^ 2 := Nat.pow_le_pow_left hc1 2
          have himpossible : c ^ 2 < c ^ 2 := by
            calc
              c ^ 2 + 1 ≤ c ^ 2 + c ^ 2 := Nat.add_le_add_left hc2 _
              _ ≤ c ^ 2 := hsquares
          simp at himpossible

        have noSolutionAtC : NoSolution c := ih c hcd
        exact noSolutionAtC d hcpos hdc

    have noSolutionAtB : NoSolution b := Nat.strongRecOn b inductionStep
    exact noSolutionAtB a hb h

end hw
