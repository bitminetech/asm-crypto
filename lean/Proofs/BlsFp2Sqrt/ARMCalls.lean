import Proofs.BlsFp2Sqrt.ARMEntry

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm)

inductive FieldRoutine where
  | multiply | addition | power | inverse
  deriving DecidableEq

def FieldRoutine.delta : FieldRoutine → Int
  | .multiply => arm64MulDelta
  | .addition => arm64AddDelta
  | .power => arm64PowerDelta
  | .inverse => arm64InverseDelta

inductive Pointer where
  | input (coefficient : Fin 2)
  | work (slot : Fin 4)
  | sqrtExponent
  deriving DecidableEq

def Pointer.address (base : Address) (origin : State) : Pointer → Address
  | .input i => (inputArea origin).base + BitVec.ofNat 64 (48 * i.val)
  | .work i => (slot origin i).base
  | .sqrtExponent => (exponentArea base).base

def Pointer.arg (register : Reg) : Pointer → Instr
  | .input i => addImm register .x20 (BitVec.ofNat 12 (48 * i.val))
  | .work i => addImm register .sp (BitVec.ofNat 12 (48 * i.val))
  | .sqrtExponent => addImm register .x23 0

structure CallSite where
  offset : Nat
  routine : FieldRoutine
  firstArg : Pointer
  secondArg : Pointer
  thirdArg : Option Pointer
  half : Bool := false
  deriving DecidableEq

def CallSite.prepare (site : CallSite) : List Instr :=
  if site.half then
    [.adr false .x2 (BitVec.ofInt 64 (arm64HalfDelta - (site.offset - 12 : Nat))),
      site.firstArg.arg .x0, move .x1 .x0]
  else
    [site.firstArg.arg .x0, site.secondArg.arg .x1] ++
      site.thirdArg.toList.map (Pointer.arg .x2)

def CallSite.call (site : CallSite) : Instr :=
  .bl (BitVec.ofInt 64 (site.routine.delta - site.offset))

def CallSite.start (site : CallSite) : Nat := site.offset - 4 * site.prepare.length

def callSites : List CallSite := [
  ⟨56,  .multiply, .work 1, .input 0, some (.input 0), false⟩,
  ⟨72,  .multiply, .work 0, .input 1, some (.input 1), false⟩,
  ⟨88,  .addition, .work 1, .work 1, some (.work 0), false⟩,
  ⟨104, .power,    .work 0, .work 1, some .sqrtExponent, false⟩,
  ⟨120, .multiply, .work 2, .work 0, some (.work 0), false⟩,
  ⟨184, .addition, .work 1, .input 0, some (.work 0), false⟩,
  ⟨200, .multiply, .work 1, .work 1, none, true⟩,
  ⟨284, .power,    .work 2, .work 1, some .sqrtExponent, false⟩,
  ⟨300, .multiply, .work 0, .work 2, some (.work 2), false⟩,
  ⟨364, .addition, .work 1, .work 2, some (.work 2), false⟩,
  ⟨376, .inverse,  .work 1, .work 0, none, false⟩,
  ⟨392, .multiply, .work 3, .input 1, some (.work 0), false⟩
]

theorem offsets_exact : callSites.map CallSite.offset = arm64CallOffsets := by decide +kernel

theorem encoding_exact :
    ∀ site ∈ callSites,
      (wrapperCode.drop (site.start / 4)).take (site.prepare.length + 1) = site.prepare ++ [site.call] := by
  decide +kernel

end Crypto.BlsFp2Sqrt.ARM64
