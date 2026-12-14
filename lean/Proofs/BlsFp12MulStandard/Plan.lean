import Reference.BlsFp12Mul

namespace Crypto.BlsFp12MulStandard

abbrev reference := Crypto.BlsFp12Mul.reference

open EthLib.Cryptography.Bls (Fp6 Fp12)

inductive Operand where
  | input (i : Fin 2)
  | other (i : Fin 2)
  | scratch (i : Fin 2)
  | sums (i : Fin 2)
  | result (i : Fin 2)
  deriving DecidableEq

def Operand.offset : Operand → Nat
  | .input i | .other i | .scratch i | .result i => 288 * i.val
  | .sums i => 576 + 288 * i.val

inductive Operation where
  | multiply (a b : Operand)
  | subtract (a b : Operand)
  | rotate (a : Operand)
  | add (a b : Operand)
  deriving DecidableEq

def Operation.first : Operation → Operand
  | .multiply a _ | .subtract a _ | .rotate a | .add a _ => a

def Operation.second : Operation → Option Operand
  | .multiply _ b | .subtract _ b | .add _ b => some b
  | .rotate _ => none

def Operation.evaluate (value : Operand → Fp6) : Operation → Fp6
  | .multiply a b => value a * value b
  | .subtract a b => value a - value b
  | .rotate a => (value a).mulByV
  | .add a b => value a + value b

inductive Destination where
  | scratch (i : Fin 2)
  | sums (i : Fin 2)
  | result (i : Fin 2)
  deriving DecidableEq

structure Site where
  destination : Destination
  operation : Operation
  deriving DecidableEq

/-- Karatsuba product with a pair of temporaries for the coefficient sums. -/
def planFor (_rv : Bool) : List Site :=
  [⟨.scratch 0, .multiply (.input 0) (.other 0)⟩,
   ⟨.scratch 1, .multiply (.input 1) (.other 1)⟩,
   ⟨.sums 0, .add (.input 0) (.input 1)⟩,
   ⟨.sums 1, .add (.other 0) (.other 1)⟩,
   ⟨.result 0, .multiply (.sums 0) (.sums 1)⟩,
   ⟨.sums 1, .subtract (.result 0) (.scratch 0)⟩,
   ⟨.result 1, .subtract (.sums 1) (.scratch 1)⟩,
   ⟨.sums 1, .rotate (.scratch 1)⟩,
   ⟨.result 0, .add (.scratch 0) (.sums 1)⟩]

abbrev plan := planFor false

structure Slots where
  input : Fp12
  other : Fp12
  scratch : Fin 2 → Fp6
  sums : Fin 2 → Fp6
  result : Fin 2 → Fp6

def Slots.read (s : Slots) : Operand → Fp6
  | .input i => if i = 0 then s.input.c0 else s.input.c1
  | .other i => if i = 0 then s.other.c0 else s.other.c1
  | .scratch i => s.scratch i
  | .sums i => s.sums i
  | .result i => s.result i

def Site.apply (site : Site) (s : Slots) : Slots :=
  let value := site.operation.evaluate s.read
  match site.destination with
  | .scratch i => { s with scratch := fun j => if i = j then value else s.scratch j }
  | .sums i => { s with sums := fun j => if i = j then value else s.sums j }
  | .result i => { s with result := fun j => if i = j then value else s.result j }

def Slots.output (s : Slots) : Fp12 := ⟨s.result 0, s.result 1⟩

theorem plan_reference (rv : Bool) (initial : Slots) :
    ((planFor rv).foldl (fun s site => site.apply s) initial).output = initial.input * initial.other := by
  cases rv <;> rfl

def Operand.initialized (written : List Destination) : Operand → Bool
  | .input _ => true
  | .other _ => true
  | .scratch i => written.contains (.scratch i)
  | .sums i => written.contains (.sums i)
  | .result i => written.contains (.result i)

def Operand.apart (d : Destination) : Operand → Bool
  | .input _ => true
  | .other _ => true
  | .scratch i => d != .scratch i
  | .sums i => d != .sums i
  | .result i => d != .result i

def Site.disjoint (site : Site) : Bool :=
  site.operation.first.apart site.destination &&
    site.operation.second.all (Operand.apart site.destination)

def Site.writes (site : Site) (written : List Destination) : List Destination :=
  site.destination :: written

def initialized (written : List Destination) : List Site → Bool
  | [] => true
  | site :: rest =>
    site.operation.first.initialized written &&
    site.operation.second.all (Operand.initialized written) &&
    site.disjoint &&
    initialized (site.writes written) rest

theorem plan_initialized_and_disjoint (rv : Bool) : initialized [] (planFor rv) = true := by
  cases rv <;> decide +kernel

end Crypto.BlsFp12MulStandard
