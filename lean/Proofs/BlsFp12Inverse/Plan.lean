import Reference.BlsFp12Inverse

namespace Crypto.BlsFp12Inverse

open EthLib.Cryptography.Bls (Fp6 Fp12)

inductive Operand where
  | input (i : Fin 2)
  | scratch (i : Fin 2)
  deriving DecidableEq

def Operand.offset : Operand → Nat
  | .input i | .scratch i => 288 * i.val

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

def plan : List Site :=
  [⟨.scratch 0, .multiply (.input 0) (.input 0)⟩,
   ⟨.scratch 1, .multiply (.input 1) (.input 1)⟩,
   ⟨.scratch 1, .rotate (.scratch 1)⟩,
   ⟨.scratch 0, .subtract (.scratch 0) (.scratch 1)⟩,
   ⟨.scratch 1, .inverse (.scratch 0)⟩,
   ⟨.scratch 0, .multiply (.input 1) (.scratch 1)⟩,
   ⟨.result 1, .negate (.scratch 0)⟩,
   ⟨.result 0, .multiply (.input 0) (.scratch 1)⟩]

structure Slots where
  input : Fp12
  scratch : Fin 2 → Fp6
  result : Fin 2 → Fp6

def Slots.read (s : Slots) : Operand → Fp6
  | .input i => if i = 0 then s.input.c0 else s.input.c1
  | .scratch i => s.scratch i

def Site.apply (site : Site) (s : Slots) : Slots :=
  let value := site.operation.evaluate s.read
  match site.destination with
  | .scratch i => { s with scratch := fun j => if i = j then value else s.scratch j }
  | .result i => { s with result := fun j => if i = j then value else s.result j }

def Slots.output (s : Slots) : Fp12 := ⟨s.result 0, s.result 1⟩

theorem plan_reference (initial : Slots) :
    (plan.foldl (fun s site => site.apply s) initial).output = initial.input.inverse :=
  rfl

def Operand.initialized (written : List (Fin 2)) : Operand → Bool
  | .input _ => true
  | .scratch i => written.contains i

def Site.separatesInverse (site : Site) : Bool :=
  match site.destination, site.operation with
  | .scratch output, .inverse (.scratch input) => decide (input ≠ output)
  | _, _ => true

def Site.writes (site : Site) (written : List (Fin 2)) : List (Fin 2) :=
  match site.destination with
  | .scratch i => i :: written
  | .result _ => written

def initialized (written : List (Fin 2)) : List Site → Bool
  | [] => true
  | site :: rest =>
    site.operation.first.initialized written &&
    site.operation.second.all (Operand.initialized written) &&
    site.separatesInverse &&
    initialized (site.writes written) rest

theorem plan_initialized_and_inverse_disjoint : initialized [] plan = true := rfl

end Crypto.BlsFp12Inverse
