/-!
# Seminar 7
Axioms and computation. Quotients.
-/


/- Propositional extensionality -/

#check_failure (rfl : True = (True ∧ True))

example : True ↔ (True ∧ True) :=
  ⟨λ _ ↦ ⟨trivial, trivial⟩, λ _ ↦ trivial⟩

#print propext

theorem thm₁ {P : Prop → Prop} (h : a ↔ b) : P a ↔ P b := by
  replace h := propext h
  rw [h]

#print axioms thm₁
#print thm₁

theorem thm₂ {P : Prop → Prop} (h : a ↔ b) : P a ↔ P b := by
  rw [h]

#print axioms thm₂
#print thm₂


/- Functional extensionality -/

def f  (n : Nat) := n
def g  (n : Nat) := 0 + n
def g' (n : Nat) := n + 0

#check_failure (rfl : f = g)
#check (rfl : f = g')

theorem f_eq_g_ext (n : Nat) : f n = g n := by
  induction n <;> simp [f, g]

#check funext

theorem f_eq_g : f = g :=
  funext f_eq_g_ext

#print axioms f_eq_g

theorem f_eq_g' : f = g := by
  funext
  apply f_eq_g_ext

-- The type of all subsets of a type A
def Set (α : Type) : Type := α → Prop
def mem (a : α) (x : Set α) : Prop := x a
infix:50 (priority := high) "∈" => mem

theorem set_ext (h : ∀ a : α, a ∈ x ↔ a ∈ y) : x = y :=
  funext (λ a ↦ propext (h a))


/- Quotients -/

#print Quot

def mod7Rel (x y : Nat) : Prop := x % 7 = y % 7

#check Quot mod7Rel
#check (Quot.mk mod7Rel 4)

#print Quot.ind
#print Quot.lift

def decide_mod7Rel (x : Nat) : Bool := x % 7 = 0

theorem decide_mod7Rel_respects (a b : Nat) (h : mod7Rel a b) : decide_mod7Rel a = decide_mod7Rel b := by
  simp only [mod7Rel, decide_mod7Rel] at *
  rw [h]

#check (Quot.lift decide_mod7Rel decide_mod7Rel_respects)

example (a : Nat) :
  Quot.lift decide_mod7Rel decide_mod7Rel_respects (Quot.mk mod7Rel a) =
  decide_mod7Rel a :=
  rfl

#check (rfl : mod7Rel 4 11)
#check_failure (rfl : Quot.mk mod7Rel 4 = Quot.mk mod7Rel 11)

#print Quot.sound

theorem eq_4_11_mod7 : Quot.mk mod7Rel 4 = Quot.mk mod7Rel 11 := by
  apply Quot.sound
  rfl

#print axioms eq_4_11_mod7
#print funext

#print Setoid

instance NatMod7 : Setoid Nat where
  r := mod7Rel
  iseqv := {
    refl := by intro; rfl
    symm := by simp only [mod7Rel]; intro x y h; symm; apply h
    trans := by simp only [mod7Rel]; intro x y z h₁ h₂; apply Eq.trans h₁ h₂
  }

#check (rfl : 4 ≈ 11)

#print Quotient
#check Quotient.mk NatMod7 4


/- Choice -/

#print Nonempty

example (α : Type) : Nonempty α ↔ ∃ _ : α, True :=
  ⟨λ ⟨x⟩ ↦ ⟨x, trivial⟩, λ ⟨x, _⟩ ↦ ⟨x⟩⟩

#print Classical.choice

noncomputable def indefiniteDescription
  {p : α → Prop} (h : ∃ x : α, p x) : {x : α // p x} :=
  Classical.choice (let ⟨x, px⟩ := h; ⟨⟨x, px⟩⟩)

#print axioms indefiniteDescription

noncomputable def choose {p : α → Prop} (h : ∃ x, p x) : α :=
  (indefiniteDescription h).val

theorem choose_spec {p : α → Prop} (h : ∃ x, p x) : p (choose h) :=
  (indefiniteDescription h).property


/- Diaconescu's theorem -/

theorem em (p : Prop) : p ∨ ¬ p :=
  let U (x : Prop) := (x =  True) ∨ p
  let V (x : Prop) := (x = False) ∨ p
  have exU : ∃ x : Prop, U x := ⟨True, Or.inl rfl⟩
  have exV : ∃ x : Prop, V x := ⟨False, Or.inl rfl⟩
  let u : Prop := choose exU
  let v : Prop := choose exV
  have u_spec : U u := choose_spec exU
  have v_spec : V v := choose_spec exV
  have not_uv_or_p : u ≠ v ∨ p :=
    sorry
  have p_to_uv : p → u = v := by
    sorry
  sorry

#print axioms em
#check Classical.em
#print Classical.em
#print axioms Classical.em

theorem propComplete (p : Prop) : p = True ∨ p = False :=
  match em p with
  | .inl hp =>
    Or.inl (propext (Iff.intro (λ _ ↦ True.intro) (λ _ ↦ hp)))
  | .inr hn =>
    Or.inr (propext (Iff.intro hn False.elim))


/- Decidable -/

#print Decidable
#print Decidable.em

example : 2 + 2 ≠ 5 := by decide

#print DecidableEq

example (n m : Nat) : n = m ∨ n ≠ m := by apply Decidable.em

#print ite

def foo (n m : Nat) : Nat :=
  if n = m then 0 else n + m


/- Native evaluation -/

-- set_option maxRecDepth 5000

theorem big_list_sum : (List.range 1_001).sum = 500_500 := by
  -- decide
  decide +native

#print axioms big_list_sum
#print big_list_sum._native.decide.ax_1_1


/- sorry -/

#check sorryAx

--theorem bad : False := sorry

#print axioms bad


/- Summary

Kernel primitive type constructions:
- Universes: Sort u : Sort (u + 1)
- Dependent functions: (x : α) → β x
- Inductive types and families
- Quotient types: Quot r

Import kernel principles:
- Non-cumulativity of Sorts
- Definitional proof irrelevance
- Impredicativity of Prop
- Restricted elimination from Prop

Standrad library logical axioms are:
- propext {a b : Prop} : (a ↔ b) → a = b
- Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} :
    r a b → Quot.mk r a = Quot.mk r b
- Classical.choice.{u} {α : Sort u} : Nonempty α → α

Derived principles:
- funext.{u, v} {α : Sort u} {β : α → Sort v}
    {f g : (x : α) → β x} (h : ∀ (x : α), f x = g x) : f = g
  follows from Quot.sound
- Classical.em (p : Prop) : p ∨ ¬p
  follows from propext, Quot.sound and Classical.choice

Additional axioms:
- sorryAx.{u} (α : Sort u) (synthetic : Bool) : α
- Native evaluation axioms
-/


/-!
# Exercises
-/


section hw

#check Function.Surjective
#print Unit
#print Nonempty
#check Classical.choice
#print Function.Surjective

  noncomputable example {f : α → β} (hf : Function.Surjective f) :
      {g : β → α // Function.RightInverse g f} := by
        let ImA (b : β) := {a : α // f a = b}
        have hA (b : β) : Nonempty (ImA b) :=
          let ⟨a, ha⟩ := hf b
          ⟨⟨a, ha⟩⟩
        let elem (b : β) : ImA b := Classical.choice (hA b)
        let g (b : β): α := (elem b).val
        have h (b : β) : f (g b) = b := by
          exact (elem b).property
        exact ⟨g, h⟩


  def choice_from_surjective_right_inverse {α : Type}
      (h : ∀ {α β : Type}  {f : α → β}, Function.Surjective f →
          {g : β → α // Function.RightInverse g f}) :
      Nonempty α → α := by
        intro ha
        let f : α → Unit := fun _ => ()
        have hf : Function.Surjective f := by
            intro u
            cases u
            cases ha with
            | intro a => exact ⟨a, rfl⟩
        let inv := h hf
        exact inv.val ()




  /--
  info: 'choice_from_surjective_right_inverse' does not depend on any axioms
  -/
  #guard_msgs in
  #print axioms choice_from_surjective_right_inverse


  #check Quot.lift
  #print Quot.lift
  #check Quot.sound
  #check Quot.ind
  #print Quot.ind
  #print Quot.sound
  #check congrArg

  inductive step : List Bool → List Bool → Prop where
  | cancel (u v : List Bool) : step (u ++ false :: true :: v) (u ++ v)

  def B : Type := Quot step

  -- Equivalence class of empty list is 1
  instance : OfNat B 1 where
    ofNat := Quot.mk step []

  -- Lift list contactenation to B
  instance : Mul B where
    mul := by
      intro x y
      let appendList (v : List Bool) : B → B :=
        Quot.lift
          (λ u : List Bool => Quot.mk step (u ++ v))
          (by
            intro a b h
            cases h with
            | cancel r t =>
                apply Quot.sound
                simp only [List.append_assoc, List.cons_append]
                exact step.cancel r (t ++ v)
          )
      let mulX : B → B :=
      Quot.lift
        (fun v : List Bool => appendList v x)
        (by
          intro v v' hv
          induction x using Quot.ind with
          | mk u =>
            cases hv with
            | cancel r t =>
              apply Quot.sound
              simp only [← List.append_assoc]
              exact step.cancel (u ++ r) t)
      exact mulX y
  #print Mul


  example (x y z : B) : x * y * z = x * (y * z) := by
    apply Quot.ind (q := x)
    intro u
    apply Quot.ind (q := y)
    intro v
    apply Quot.ind (q := z)
    intro w
    exact congrArg (Quot.mk step) (List.append_assoc u v w)

  example (x : B) : x * 1 = x := by
    apply Quot.ind (q := x)
    intro u
    exact congrArg (Quot.mk step) (List.append_nil u)

  example (x : B) : 1 * x = x := by
    apply Quot.ind (q := x)
    intro u
    exact congrArg (Quot.mk step) (List.nil_append u)


  def L : B := Quot.mk step [false]
  def R : B := Quot.mk step [true]

  example : L * R = 1 := by
    apply Quot.sound
    exact step.cancel [] []

  def auxCounter : List Bool → Nat → Nat
    | [], n => n
    | false :: xs, n => auxCounter xs (n + 1)
    | true :: xs, n => auxCounter xs n.pred

  theorem eqCounter (u v : List Bool) : ∀ n : Nat,
    auxCounter (u ++ (false :: true :: v)) n = auxCounter (u ++ v) n := by
      induction u with
      | nil => intro n; rfl
      | cons b t ih =>
        intro n
        cases b with
        | false => exact ih (n + 1)
        | true => exact ih n.pred


  example : R * L ≠ 1 := by
    apply Ne.intro
    intro h
    let f : B → Nat := Quot.lift (λ xs ↦ auxCounter xs 0)
      (by
        intro a b h
        cases h with
        | cancel u v => exact eqCounter u v 0
      )
    have he : f (R * L) = f 1 := congrArg f h
    have one_zeroEq : 1 ≠  0 := by exact Nat.one_ne_zero
    exact one_zeroEq he


  instance : Pow B Nat where
    pow :=
      let rec pow' b
        | 0     => 1
        | n + 1 => (pow' b n) * b
      pow'

  theorem powList (b : Bool) (n : Nat) :
    (show B from Quot.mk step [b]) ^ n =
      Quot.mk step (List.replicate n b) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let a : B := Quot.mk step [b]
      have h : a ^ n * a = Quot.mk step (List.replicate n b ++ [b]) :=
        congrArg (λ z : B ↦ z * a) ih
      rw [List.replicate_succ']
      exact h

  theorem listTFForm (xs : List Bool) :
      ∃ m n : Nat, Quot.mk step xs =
        Quot.mk step (List.replicate m true ++ List.replicate n false) := by
    induction xs with
    | nil => exact ⟨0, 0, rfl⟩
    | cons b xs ih =>
      cases ih with
      | intro m hm =>
        cases hm with
        | intro n h =>
          have hb : Quot.mk step (b :: xs) =
              Quot.mk step (b :: (List.replicate m true ++ List.replicate n false)) :=
            congrArg (fun z : B => (show B from Quot.mk step [b]) * z) h
          cases b with
          | true => exact ⟨m + 1, n, hb⟩
          | false =>
            cases m with
            | zero => exact ⟨0, n + 1, hb⟩
            | succ m =>
              exact ⟨m, n, hb.trans
                (Quot.sound (step.cancel [] (List.replicate m true ++ List.replicate n false)))⟩

  example (x : B) : ∃ m n : Nat, x = R ^ m * L ^ n := by
    apply Quot.ind (q := x)
    intro xs
    cases listTFForm xs with
    | intro m hm =>
      cases hm with
      | intro n h =>
        apply Exists.intro m
        apply Exists.intro n
        have hR : R ^ m = Quot.mk step (List.replicate m true) := powList true m
        have hL : L ^ n = Quot.mk step (List.replicate n false) := powList false n
        rw [hR, hL]
        exact h

  def precalcList : Bool → Nat × Nat → Nat × Nat
  | true, (m, n) => (m + 1, n)
  | false, (0, n) => (0, n + 1)
  | false, (m + 1, n) => (m, n)

  def wordCounts : List Bool → Nat × Nat
  | [] => (0, 0)
  | b :: xs => precalcList b (wordCounts xs)

  theorem wordCounts_verify (m n : Nat) : wordCounts (List.replicate m true ++ List.replicate n false)
  = (m, n) := by
    induction m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append]
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [List.replicate_succ, wordCounts, ih, precalcList]
    | succ m ih =>
        simp only [List.replicate_succ, List.cons_append, wordCounts, ih, precalcList]

  theorem wordCounts_cancel (u v : List Bool) :
      wordCounts (u ++ (false :: true :: v)) = wordCounts (u ++ v) := by
    induction u with
    | nil =>
      simp only [List.nil_append, wordCounts]
      rfl
    | cons b u ih =>
      exact congrArg (precalcList b) ih


  example (m n m' n' : Nat) :
      R ^ m * L ^ n = R ^ m' * L ^ n' →
      m = m' ∧ n = n' := by
      intro h
      let counts : B → Nat × Nat := Quot.lift wordCounts (by
        intro xs ys hs
        cases hs with
        | cancel u v => exact wordCounts_cancel u v)
      have hcounts (a b : Nat) : counts (R ^ a * L ^ b) = (a, b) := by
        have hR : R ^ a = Quot.mk step (List.replicate a true) := powList true a
        have hL : L ^ b = Quot.mk step (List.replicate b false) := powList false b
        rw [hR, hL]
        exact wordCounts_verify a b
      have hp := congrArg counts h
      rw [hcounts m n, hcounts m' n'] at hp
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end hw
