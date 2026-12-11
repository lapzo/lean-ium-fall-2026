/- Implicit arguments -/

def id1 : (α : Type) → α → α := λ _ x ↦ x

#check id1
#check id1 Nat 5
#check id1 Prop True
#check_failure id1 5

def id2 : {α : Type} → α → α := λ x ↦ x

#check id2
#check id2 5
#check id2 True
#check_failure id2 Nat 5
#check @id2
#check @id2 Nat 5

def compose {α β γ : Type} (f : α → β) (g : β → γ) :
  α → γ := λ x ↦ g (f x)

/- Structures -/

structure PointNatNat : Type where
  mk ::
  x : Nat
  y : Nat

#check PointNatNat
#check PointNatNat.mk
#check PointNatNat.x
#check PointNatNat.y

#check PointNatNat.mk 1 2
#check ({ x := 1, y := 2 } : PointNatNat)
#check ({ y := 2, x := 1 } : PointNatNat)
#check_failure {x := 1, y := 2}

#check_failure {x := 1, y := 2 : Nat}
#check {x := 1, y := 2 : PointNatNat}
#check {x := 1, y := (2 : Nat) : PointNatNat}

def pp : PointNatNat := {x := 0, y := 0}

#eval {pp with x := 3}

#check (⟨0, 1⟩ : PointNatNat)
#eval pp.1
#eval pp.2

structure PointNatNatNat extends PointNatNat where
  z : Nat

#check {x := 0, y := 0, z := 0 : PointNatNatNat}
#check PointNatNatNat.toPointNatNat

structure Prod' (A B : Type) : Type where
  fst : A
  snd : B

#check Prod' Nat Prop

#check Prod
#print Prod
#check Prod Nat Nat
#check Nat × Nat

structure PointType where
  A : Type
  x : A
  y : A

#check { A := Nat, x := 0, y := 0 : PointType }

/- Propositions as Types -/
#check Prop
#check False
#check True

section CH
  axiom And' : Prop → Prop → Prop
  axiom Implies : Prop → Prop → Prop

  variable (p q r : Prop)

  #check Implies (And' p q) (And' q p)

  variable (Proof : Prop → Type)

  variable (modus_ponens : Proof (Implies p q) → Proof p → Proof q)
  variable (implies_intro : (Proof p → Proof q) → Proof (Implies p q))

  /-
  First, we can get rid of `Proof` and identify `Proof p` with `p` itself!
  Second, above axioms show that:
    modus_ponens p q  : Implies p q → (p → q)
    implies_intro p q : (p → q) → Implies p q

  So, we can try identifying Implies p q with the λction space (p → q)
  -/

  #check p

  variable (t : p)
  #check t

  #check (p → q → p)
end CH

/- Implication -/
variable {p q r : Prop}

theorem t1 : p → q → p := λ hp _ ↦ hp

#check t1
#print t1

theorem t1' : p → q → p :=
  λ hp : p ↦
  λ _ : q ↦
  show p from hp

theorem t2 (hp : p) : q → p := t1 hp

example : p → p := λ hp : p ↦ show p from hp
example : (p → q) → (q → r) → p → r :=
λ hpq : (p → q) ↦
λ hqr : (q → r) ↦
λ hp : p ↦ hqr (hpq hp)


example : (p → (q → r)) → (p → q) → p → r :=
λ hpqr : (p → (q → r)) ↦
λ hpq : (p → q) ↦
λ hp : p ↦
hpqr hp (hpq hp)

/- And -/
#check And
#print And
#check And p q
#check p ∧ q

example : p → q → p ∧ q := λ hp hq ↦ ⟨hp, hq⟩
example : p ∧ q → q ∧ p := λ hpq : (p ∧ q) ↦ ⟨hpq.right, hpq.left⟩

/- Or -/

#check Or
#print Or
#check Or p q
#check p ∨ q
#check Or.inl
#check Or.inr
#check Or.elim

example : p ∨ q → q ∨ p :=
  λ h ↦ Or.elim h (λ hp ↦ Or.inr hp) (λ hq ↦ Or.inl hq)

/- True -/

#check True
#check True.intro
#check trivial
#print trivial

example : p → True :=
  λ _ ↦ trivial
example : (p ∨ True) ∧ True :=
  ⟨Or.inr True.intro, True.intro⟩

/- False -/

#check False
#check False.elim

example : False → p := False.elim

/- Not -/
#check Not
#print Not
#check Not p
#check ¬ p

example : (p → ¬ p → q) :=
  λ hp hnp ↦ False.elim (hnp hp)

example : (p → q) → (¬ q → ¬ p) :=
  λ hpq hnq ↦ λ hp : p ↦ hnq (hpq hp)

/- Iff -/

#check Iff
#print Iff
#check Iff p q
#check p ↔ q
#check False.elim

example : p ↔ p ∧ p :=
  ⟨λ hp ↦ ⟨hp, hp⟩,
  λ hpp ↦ hpp.left⟩
example : p ∧ q ↔ q ∧ p :=
  ⟨λ hpq ↦ ⟨hpq.right, hpq.left⟩,
   λ hqp ↦ ⟨hqp.right, hqp.left⟩ ⟩

/- Local definitions -/
example : p ∧ (q ∨ r) ↔ (p ∧ q) ∨ (p ∧ r) :=
  Iff.intro
    (λ h : p ∧ (q ∨ r) ↦
      have hp : p := h.left
      Or.elim (h.right)
        (λ hq : q ↦
          show (p ∧ q) ∨ (p ∧ r) from Or.inl ⟨hp, hq⟩)
        (λ hr : r ↦
          show (p ∧ q) ∨ (p ∧ r) from Or.inr ⟨hp, hr⟩))
    (λ h : (p ∧ q) ∨ (p ∧ r) ↦
      Or.elim h
        (λ hpq : p ∧ q ↦
          have hp : p := hpq.left
          let hq : q := hpq.right
          show p ∧ (q ∨ r) from ⟨hp, Or.inl hq⟩)
        (λ hpr : p ∧ r ↦
          have hp : p := hpr.left
          have hr : r := hpr.right
          show p ∧ (q ∨ r) from ⟨hp, Or.inr hr⟩))

/- Classical logic -/

#check Classical.em

example : ¬¬ p → p :=
  λ h ↦ Or.elim (Classical.em p)
    (λ hp ↦ hp)
    (λ hnp ↦ False.elim (h hnp))
example : ¬(p ∧ ¬q) → (p → q) :=
  λ h ↦ λ hp : p ↦ Or.elim (Classical.em q)
  (λ hq ↦ hq)
  (λ hnq ↦ False.elim (h ⟨hp, hnq⟩ ))
-- p ∧ (q -> False) -> False ~
/-!
# Exercises
-/

  /- Classical.em is not required: -/
example : (p ∧ q) ∧ r ↔ p ∧ (q ∧ r) :=
  ⟨
    λ hpq ↦ ⟨hpq.left.left, ⟨hpq.left.right, hpq.right⟩⟩,
    λ hqr ↦ ⟨ ⟨hqr.left, hqr.right.left⟩, hqr.right.right ⟩
  ⟩

example : (p ∨ q) ∨ r ↔ p ∨ (q ∨ r) :=
  ⟨
    λ h ↦
      Or.elim h
        (λ hpq ↦
          Or.elim hpq
            (λ hp ↦ Or.inl hp)
            (λ hq ↦ Or.inr (Or.inl hq))
        )
        (λ hr ↦ Or.inr (Or.inr hr)),
    λ hh ↦
      Or.elim hh
        (λ hp ↦ Or.inl (Or.inl hp))
        (λ hqr ↦
          Or.elim hqr
            (λ hq ↦ Or.inl (Or.inr hq))
            (λ hr ↦ Or.inr hr)
        )
  ⟩

 example : p ∨ (q ∧ r) ↔ (p ∨ q) ∧ (p ∨ r) :=
  Iff.intro
    (λ h : p ∨ (q ∧ r) ↦
      Or.elim h
        (λ hp : p ↦
          ⟨Or.inl hp, Or.inl hp⟩)
        (λ hqr : q ∧ r ↦
          ⟨Or.inr hqr.left, Or.inr hqr.right⟩)
    )
    (λ h : (p ∨ q) ∧ (p ∨ r) ↦
      Or.elim h.left
        (λ hp : p ↦ Or.inl hp)
        (λ hq : q ↦
          Or.elim h.right
            (λ hp ↦ Or.inl hp)
            (λ hr ↦ Or.inr ⟨hq, hr⟩)
        )
    )

example : (p → (q → r)) ↔ (p ∧ q → r) :=
  Iff.intro
    (λ h : p → (q → r) ↦
      λ hpq : p ∧ q ↦
        h hpq.left hpq.right
    )
    (λ h : p ∧ q → r ↦
      λ hp : p ↦
        λ hq : q ↦
          h ⟨hp, hq⟩
    )

  example : ((p ∨ q) → r) ↔ (p → r) ∧ (q → r) :=
    Iff.intro
      (λ h : ((p ∨ q) → r) ↦
        ⟨
          λ hp : p ↦ h (Or.inl hp),
          λ hq : q ↦ h (Or.inr hq)
        ⟩
      )
      (λ h : (p → r) ∧ (q → r) ↦
          λ hpq : p ∨ q ↦
          Or.elim hpq
            (λ hp : p ↦ h.left hp)
            (λ hq : q ↦ h.right hq)
      )
  example : ¬(p ∨ q) ↔ ¬p ∧ ¬q :=
    ⟨
      λ hnpq : ¬(p ∨ q) ↦
        ⟨λ hp : p ↦ hnpq (Or.inl hp),
        λ hq : q ↦  hnpq (Or.inr hq)
        ⟩,
      λ hnpq : (¬p ∧ ¬q) ↦
        λ hpq : (p ∨ q) ↦
          Or.elim hpq
            (λ hp : p ↦ hnpq.left hp)
            (λ hq : q ↦ hnpq.right hq)
    ⟩
  example : ¬p ∨ ¬q → ¬(p ∧ q) :=
    λ hnpq : ¬p ∨ ¬q ↦
      λ hpq : p ∧ q ↦
      Or.elim hnpq
        (λ hnp : ¬p ↦ hnp hpq.left)
        (λ hnq : ¬q ↦ hnq hpq.right)

  example : ¬(p ∧ ¬p) :=
    λ h : p ∧ ¬p ↦ h.right h.left

  example : p ∧ ¬q → ¬(p → q) :=
    λ h : (p ∧ ¬q) ↦
      λ hpq : p → q ↦
        h.right (hpq h.left)
  example : ¬p → (p → q) :=
    λ hp : ¬p ↦
      λ h : p ↦ False.elim (hp h)

  example : (¬p ∨ q) → (p → q) :=
   λ hpq : ¬p ∨ q ↦
    λ hp : p ↦
      Or.elim hpq
      (λ hnp : ¬p ↦ False.elim (hnp hp))
      (λ hq : q ↦ hq)
  example : p ∨ False ↔ p :=
    ⟨
      λ hpf : (p ∨ False) ↦
      Or.elim hpf
      (λ hp : p ↦ hp)
      (λ hf : False ↦ False.elim (hf)),
      λ hp : p ↦ Or.inl hp
    ⟩
  example : p ∧ False ↔ False :=
    ⟨
      λ hpf : p ∧ False ↦ hpf.right,
      λ hf : False ↦ False.elim hf
    ⟩
  example : (p → q) → (¬q → ¬p) :=
    λ hpq : (p → q) ↦
      λ hnq : ¬q ↦
      λ hp : p ↦
      hnq (hpq hp)


  /- Classical.em is required: -/
  example : (p → q ∨ r) → ((p → q) ∨ (p → r)) :=
  λ hpqr : p → q ∨ r ↦
    Or.elim (Classical.em q)
      (λ hq ↦ Or.inl (λ _ : p ↦ hq))
      (λ hnq ↦ Or.inr (λ hp : p ↦
      Or.elim (hpqr hp)
      (λ hq ↦ False.elim (hnq hq))
       λ hr ↦ hr
      ))
  example : ¬(p ∧ q) → ¬p ∨ ¬q :=
  λ hpq : ¬(p ∧ q) ↦
    Or.elim (Classical.em p)
    (λ hp ↦
      Or.elim (Classical.em q)
        (λ hq ↦ False.elim (hpq ⟨hp, hq⟩))
        (λ hnq ↦ Or.inr hnq)
    )
    (λ hnp ↦ Or.inl hnp)
  example : ¬(p → q) → p ∧ ¬q :=
    λ hnpq : ¬(p → q) ↦
      Or.elim (Classical.em p)
        (λ hp ↦ ⟨hp, λ hq : q ↦ hnpq (λ _ : p ↦ hq)⟩)
        (λ hnp ↦ False.elim (hnpq (λ hp : p ↦ False.elim (hnp hp))))
  example : (p → q) → (¬p ∨ q) :=
  λ hpq : (p → q) ↦
    Or.elim (Classical.em p)
      (λ hp ↦ Or.inr (hpq hp))
      (λ hnp ↦ Or.inl hnp)

  example : (¬q → ¬p) → (p → q) :=
    λ hnqp : (¬q → ¬p) ↦
      Or.elim (Classical.em q)
        (λ hq ↦ λ _ : p ↦ hq)
        (λ hnq ↦ λ hp : p ↦ False.elim ((hnqp hnq) hp))
  example : p ∨ ¬p :=
    Or.elim (Classical.em p)
    (λ hp ↦ Or.inl hp)
    (λ hnp ↦ Or.inr hnp)
  example : (((p → q) → p) → p) :=
    λ hpqp : ((p → q) → p) ↦
      Or.elim (Classical.em p)
      (λ hp ↦ hp)
      (λ hnp ↦ hpqp (λ hp : p ↦ False.elim (hnp hp)))
