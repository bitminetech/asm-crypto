import Reference.BlsFp12CyclotomicSquare

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare

open EthLib.Cryptography.Bls (Fp2 Fp12)

inductive Operand where
  | input (index : Fin 6)
  | scratch (index : Fin 8)
  deriving DecidableEq

inductive Destination where
  | output (index : Fin 6)
  | scratch (index : Fin 8)
  deriving DecidableEq

inductive Operation where
  | multiply (left right : Operand)
  | add (left right : Operand)
  | subtract (left right : Operand)
  | nonresidue (value : Operand)
  deriving DecidableEq

structure Site where
  destination : Destination
  operation : Operation
  deriving DecidableEq

def Operand.offset : Operand → Nat
  | .input i => 96 * i.val
  | .scratch i => 96 * i.val

def Destination.offset : Destination → Nat
  | .output i => 96 * i.val
  | .scratch i => 96 * i.val

def Operation.first : Operation → Operand
  | .multiply a _ | .add a _ | .subtract a _ | .nonresidue a => a

def Operation.second : Operation → Option Operand
  | .multiply _ b | .add _ b | .subtract _ b => some b
  | .nonresidue _ => none

private def squarePair (a b : Fin 6) (real imag : Fin 8) : List Site :=
  [⟨.scratch imag, .multiply (.input a) (.input b)⟩,
   ⟨.scratch 6, .add (.input a) (.input b)⟩,
   ⟨.scratch 7, .nonresidue (.input b)⟩,
   ⟨.scratch 7, .add (.scratch 7) (.input a)⟩,
   ⟨.scratch 6, .multiply (.scratch 6) (.scratch 7)⟩,
   ⟨.scratch 6, .subtract (.scratch 6) (.scratch imag)⟩,
   ⟨.scratch 7, .nonresidue (.scratch imag)⟩,
   ⟨.scratch real, .subtract (.scratch 6) (.scratch 7)⟩,
   ⟨.scratch imag, .add (.scratch imag) (.scratch imag)⟩]

private def assemble (index : Fin 6) (square : Fin 8) (negative : Bool) : List Site :=
  [⟨.scratch 6, if negative then .subtract (.scratch square) (.input index)
      else .add (.scratch square) (.input index)⟩,
   ⟨.scratch 6, .add (.scratch 6) (.scratch 6)⟩,
   ⟨.output index, .add (.scratch 6) (.scratch square)⟩]

/-- The calls, in execution order, after the prologue has captured the pointers. -/
def plan : List Site :=
  squarePair 0 4 0 1 ++ squarePair 3 2 2 3 ++ squarePair 1 5 4 5 ++
    assemble 0 0 true ++ assemble 4 1 false ++
    [⟨.scratch 7, .nonresidue (.scratch 5)⟩] ++ assemble 3 7 false ++
    assemble 2 4 true ++ assemble 1 2 true ++ assemble 5 3 false

structure Values where
  inPlace : Bool
  input : Fin 6 → Fp2
  output : Fin 6 → Option Fp2
  scratch : Fin 8 → Option Fp2

def Values.read (value : Values) : Operand → Option Fp2
  | .input i => some (value.input i)
  | .scratch i => value.scratch i

def Values.store (value : Values) (coefficient : Fp2) : Destination → Values
  | .output i => { value with
      input := fun j => if value.inPlace && j == i then coefficient else value.input j
      output := fun j => if j = i then some coefficient else value.output j }
  | .scratch i => { value with scratch := fun j => if j = i then some coefficient else value.scratch j }

def Operation.evaluate (value : Values) : Operation → Option Fp2
  | .multiply a b => (· * ·) <$> value.read a <*> value.read b
  | .add a b => (· + ·) <$> value.read a <*> value.read b
  | .subtract a b => (· - ·) <$> value.read a <*> value.read b
  | .nonresidue a => Fp2.mulByOnePlusI <$> value.read a

def runPlan (value : Values) : List Site → Option Values
  | [] => some value
  | site :: rest => do
    let found ← site.operation.evaluate value
    runPlan (value.store found site.destination) rest

def coefficients (a : Fp12) : Fin 6 → Fp2
  | 0 => a.c0.c0
  | 1 => a.c0.c1
  | 2 => a.c0.c2
  | 3 => a.c1.c0
  | 4 => a.c1.c1
  | 5 => a.c1.c2

def initialValues (inPlace : Bool) (a : Fp12) : Values :=
  ⟨inPlace, coefficients a, fun _ => none, fun _ => none⟩

def Values.result (value : Values) : Option Fp12 := do
  let c0 ← value.output 0
  let c1 ← value.output 1
  let c2 ← value.output 2
  let c3 ← value.output 3
  let c4 ← value.output 4
  let c5 ← value.output 5
  pure ⟨⟨c0, c1, c2⟩, ⟨c3, c4, c5⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem plan_coefficient_square (inPlace : Bool) (a : Fp12) :
    (runPlan (initialValues inPlace a) plan).bind Values.result = some (coefficientSquare a) := by
  cases inPlace <;> rfl

end Crypto.BlsFp12CyclotomicSquare
