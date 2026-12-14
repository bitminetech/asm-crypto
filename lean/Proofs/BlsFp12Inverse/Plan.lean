import Reference.BlsFp12Inverse

namespace Crypto.BlsFp12Inverse

open EthLib.Cryptography.Bls (Fp6 Fp12)

inductive Operand where
  | input (i : Fin 2)
  | scratch (i : Fin 2)
  | result (i : Fin 2)
  deriving DecidableEq

def Operand.offset : Operand → Nat
  | .input i | .scratch i | .result i => 288 * i.val

inductive Operation where
  | multiply (a b : Operand)
  | subtract (a b : Operand)
  | rotate (a : Operand)
  | inverse (a : Operand)
  | negate (a : Operand)
  deriving DecidableEq

def Operation.first : Operation → Operand
  | .multiply a _ | .subtract a _ | .rotate a | .inverse a | .negate a => a

def Operation.second : Operation → Option Operand
  | .multiply _ b | .subtract _ b => some b
  | .rotate _ | .inverse _ | .negate _ => none

def Operation.evaluate (value : Operand → Fp6) : Operation → Fp6
  | .multiply a b => value a * value b
  | .subtract a b => value a - value b
  | .rotate a => (value a).mulByV
  | .inverse a => (value a).inverse
  | .negate a => -(value a)

inductive Destination where
  | scratch (i : Fin 2)
  | result (i : Fin 2)
  deriving DecidableEq

structure Site where
  destination : Destination
  operation : Operation
  deriving DecidableEq

/-- RV64 stores the second square in the first stack slot to use compressed
    addressing. The other targets use the high output half until negation. -/
def planFor (rv : Bool) : List Site :=
  [⟨.result 0, .multiply (.input 0) (.input 0)⟩,
   ⟨if rv then .scratch 0 else .result 1, .multiply (.input 1) (.input 1)⟩,
   ⟨.scratch 1, .rotate (if rv then .scratch 0 else .result 1)⟩,
   ⟨.scratch 0, .subtract (.result 0) (.scratch 1)⟩,
   ⟨.scratch 1, .inverse (.scratch 0)⟩,
   ⟨.scratch 0, .multiply (.input 1) (.scratch 1)⟩,
   ⟨.result 1, .negate (.scratch 0)⟩,
   ⟨.result 0, .multiply (.input 0) (.scratch 1)⟩]

abbrev plan := planFor false

structure Slots where
  input : Fp12
  scratch : Fin 2 → Fp6
  result : Fin 2 → Fp6

def Slots.read (s : Slots) : Operand → Fp6
  | .input i => if i = 0 then s.input.c0 else s.input.c1
  | .scratch i => s.scratch i
  | .result i => s.result i

def Site.apply (site : Site) (s : Slots) : Slots :=
  let value := site.operation.evaluate s.read
  match site.destination with
  | .scratch i => { s with scratch := fun j => if i = j then value else s.scratch j }
  | .result i => { s with result := fun j => if i = j then value else s.result j }

def Slots.output (s : Slots) : Fp12 := ⟨s.result 0, s.result 1⟩

theorem plan_reference (rv : Bool) (initial : Slots) :
    ((planFor rv).foldl (fun s site => site.apply s) initial).output = initial.input.inverse := by
  cases rv <;> rfl

def Operand.initialized (written : List Destination) : Operand → Bool
  | .input _ => true
  | .scratch i => written.contains (.scratch i)
  | .result i => written.contains (.result i)

def Operand.apart (d : Destination) : Operand → Bool
  | .input _ => true
  | .scratch i => d != .scratch i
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

end Crypto.BlsFp12Inverse
