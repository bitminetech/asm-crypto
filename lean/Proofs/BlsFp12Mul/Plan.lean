import Reference.BlsFp12Mul

namespace Crypto.BlsFp12Mul

open EthLib.Cryptography.Bls (Fp6 Fp12)

inductive Operand where
  | left (i : Fin 2)
  | right (i : Fin 2)
  | scratch (i : Fin 4)
  deriving DecidableEq

inductive Output where
  | scratch (i : Fin 4)
  | low
  deriving DecidableEq

inductive Operation where
  | multiply (a b : Operand)
  | add (a b : Operand)
  | subtract (a b : Operand)
  | rotate (a : Operand)

structure Site where
  output : Output
  operation : Operation

def plan : List Site :=
  [⟨.scratch 0, .multiply (.left 0) (.right 0)⟩,
   ⟨.scratch 1, .multiply (.left 1) (.right 1)⟩,
   ⟨.scratch 2, .add (.left 0) (.left 1)⟩,
   ⟨.scratch 3, .add (.right 0) (.right 1)⟩,
   ⟨.scratch 2, .multiply (.scratch 2) (.scratch 3)⟩,
   ⟨.scratch 2, .subtract (.scratch 2) (.scratch 0)⟩,
   ⟨.scratch 2, .subtract (.scratch 2) (.scratch 1)⟩,
   ⟨.scratch 1, .rotate (.scratch 1)⟩,
   ⟨.low, .add (.scratch 0) (.scratch 1)⟩]

def Operand.offset : Operand → Nat
  | .left i | .right i => 288 * i.val
  | .scratch i => 288 * i.val

def Operation.inputs : Operation → List Operand
  | .multiply a b | .add a b | .subtract a b => [a, b]
  | .rotate a => [a]

def Operation.evaluate (resolve : Operand → Fp6) : Operation → Fp6
  | .multiply a b => resolve a * resolve b
  | .add a b => resolve a + resolve b
  | .subtract a b => resolve a - resolve b
  | .rotate a => (resolve a).mulByV

structure Slots where
  a : Fp12
  b : Fp12
  work : Fin 4 → Fp6
  low : Fp6

def Slots.read (s : Slots) : Operand → Fp6
  | .left i => if i = 0 then s.a.c0 else s.a.c1
  | .right i => if i = 0 then s.b.c0 else s.b.c1
  | .scratch i => s.work i

def Slots.write (s : Slots) (result : Fp6) : Output → Slots
  | .scratch i => { s with work := fun j => if i = j then result else s.work j }
  | .low => { s with low := result }

def applySite (site : Site) (s : Slots) : Slots :=
  s.write (site.operation.evaluate s.read) site.output

def result (s : Slots) : Fp12 := ⟨s.low, s.work 2⟩

theorem plan_reference (s : Slots) : result (plan.foldl (fun state site => applySite site state) s) =
    Fp12.mul s.a s.b := rfl

def Operand.ready (written : List (Fin 4)) : Operand → Bool
  | .left _ | .right _ => true
  | .scratch i => written.contains i

def validSuffix (written : List (Fin 4)) : List Site → Bool
  | [] => true
  | ⟨out, op⟩ :: tail =>
    op.inputs.all (Operand.ready written) &&
      match out with
      | .scratch i => validSuffix (i :: written) tail
      | .low => tail.isEmpty

theorem plan_initialized : validSuffix [] plan = true := rfl

end Crypto.BlsFp12Mul
