import Reference.BlsFp12Square
import Proofs.BlsFp12Mul.Values

namespace Crypto.BlsFp12Square

open Crypto.BlsFp12Mul (fromFp6_injective)
open Crypto.BlsFp6Mul (fromFp6 fromFp2 fp2_add)
open EthLib.Cryptography.Bls (Fp6 Fp12)

inductive Operand where
  | input (i : Fin 2)
  | scratch (i : Fin 3)
  deriving DecidableEq

def Operand.offset : Operand → Nat
  | .input i => 288 * i.val
  | .scratch i => 288 * i.val

def Operand.ready (written : List (Fin 3)) : Operand → Bool
  | .input _ => true
  | .scratch i => written.contains i

inductive Operation where
  | multiply (a b : Operand)
  | add (a b : Operand)
  | subtract (a b : Operand)
  | rotate (a : Operand)

def Operation.firstArg : Operation → Operand
  | .multiply a _ | .add a _ | .subtract a _ | .rotate a => a

def Operation.secondArg : Operation → Option Operand
  | .multiply _ b | .add _ b | .subtract _ b => some b
  | .rotate _ => none

def Operation.inputs : Operation → List Operand
  | .multiply a b | .add a b | .subtract a b => [a, b]
  | .rotate a => [a]

def Operation.evaluate (resolve : Operand → Fp6) : Operation → Fp6
  | .multiply a b => resolve a * resolve b
  | .add a b => resolve a + resolve b
  | .subtract a b => resolve a - resolve b
  | .rotate a => (resolve a).mulByV

inductive Destination where
  | scratch (i : Fin 3)
  | result (i : Fin 2)
  deriving DecidableEq

structure Site where
  destination : Destination
  operation : Operation

def plan : List Site :=
  [⟨.scratch 0, .multiply (.input 0) (.input 1)⟩,
   ⟨.scratch 1, .add (.input 0) (.input 1)⟩,
   ⟨.scratch 2, .rotate (.input 1)⟩,
   ⟨.scratch 2, .add (.scratch 2) (.input 0)⟩,
   ⟨.scratch 1, .multiply (.scratch 1) (.scratch 2)⟩,
   ⟨.scratch 1, .subtract (.scratch 1) (.scratch 0)⟩,
   ⟨.scratch 2, .rotate (.scratch 0)⟩,
   ⟨.result 0, .subtract (.scratch 1) (.scratch 2)⟩,
   ⟨.result 1, .add (.scratch 0) (.scratch 0)⟩]

structure Slots where
  input : Fp12
  scratch : Fin 3 → Fp6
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

private theorem fp6_add_comm (a b : Fp6) : a + b = b + a := by
  apply fromFp6_injective
  change (fromFp2 (a.c0 + b.c0), fromFp2 (a.c1 + b.c1), fromFp2 (a.c2 + b.c2)) =
    (fromFp2 (b.c0 + a.c0), fromFp2 (b.c1 + a.c1), fromFp2 (b.c2 + a.c2))
  simp only [fp2_add, Crypto.BlsFp6Mul.add_comm]

set_option maxRecDepth 16000 in
theorem plan_reference (initial : Slots) :
    (plan.foldl (fun s site => site.apply s) initial).output = Fp12.square initial.input := by
  change
    (⟨(initial.input.c0 + initial.input.c1) * (initial.input.c1.mulByV + initial.input.c0) -
      initial.input.c0 * initial.input.c1 - (initial.input.c0 * initial.input.c1).mulByV,
      initial.input.c0 * initial.input.c1 + initial.input.c0 * initial.input.c1⟩ : Fp12) =
      Fp12.square initial.input
  rw [fp6_add_comm initial.input.c1.mulByV initial.input.c0]
  rfl

def ready (written : List (Fin 3)) : List Site → Bool
  | [] => true
  | site :: tail => site.operation.inputs.all (Operand.ready written) &&
    match site.destination with
    | .scratch i => ready (i :: written) tail
    | .result _ => site.operation.inputs.all (fun
        | .scratch _ => true
        | _ => false) &&
        tail.all (fun later =>
          match later.destination with
          | .scratch _ => false
          | .result _ => true) && ready written tail

theorem plan_initialized_and_alias_safe : ready [] plan = true := rfl

end Crypto.BlsFp12Square
