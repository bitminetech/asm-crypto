import Proofs.BlsFp2Sqrt.RISCVCode
import Proofs.BlsFp2Mul.RISCVCode

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Reg)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (scalar)

inductive FieldRoutine where
  | multiply | addition | power | inverse
  deriving DecidableEq

def FieldRoutine.delta : FieldRoutine → Int
  | .multiply => riscvMulDelta
  | .addition => riscvAddDelta
  | .power => riscvPowerDelta
  | .inverse => riscvInverseDelta

inductive Pointer where
  | input (coefficient : Fin 2)
  | work (slot : Fin 4)
  | sqrtExponent
  deriving DecidableEq

def move (dst src : Reg) : Op := .core (scalar (.add dst 0 src) 2)

def Pointer.arg (reg : Reg) : Pointer → Op
  | .input lane =>
    if lane.val = 0 then move reg 18
    else .core (scalar (.addi reg 18 48#64) 4)
  | .work lane =>
    if lane.val = 0 then move reg 2
    else .core (scalar (.addi reg 2 (BitVec.ofNat 64 (48 * lane.val))) 2)
  | .sqrtExponent => move reg 21

structure CallSite where
  offset : Nat
  routine : FieldRoutine
  firstArg : Pointer
  secondArg : Pointer
  thirdArg : Option Pointer
  half : Bool := false

def CallSite.prepare (site : CallSite) : List Op :=
  if site.half then
    [.core (scalar (.auipc 11 32768#64) 4), .core (scalar (.addi 11 11 1228#64) 4),
      site.firstArg.arg 10, (Pointer.work 1).arg 12]
  else
    [site.firstArg.arg 10, site.secondArg.arg 11] ++ site.thirdArg.toList.map (Pointer.arg 12)

def CallSite.call (site : CallSite) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (site.routine.delta - site.offset)))))

def CallSite.start (site : CallSite) : Nat := site.offset - (site.prepare.map Op.width).sum

def sites : List CallSite := [
  ⟨46, .multiply, .input 0, .input 0, some (.work 2), false⟩,
  ⟨60, .multiply, .input 1, .input 1, some (.work 0), false⟩,
  ⟨70, .addition, .work 2, .work 0, some (.work 1), false⟩,
  ⟨80,  .power,    .work 1, .sqrtExponent, some (.work 0), false⟩,
  ⟨90, .multiply, .work 0, .work 0, some (.work 2), false⟩,
  ⟨128, .addition, .input 0, .work 0, some (.work 2), false⟩,
  ⟨144, .multiply, .work 2, .work 2, some (.work 1), true⟩,
  ⟨212, .power,    .work 1, .sqrtExponent, some (.work 2), false⟩,
  ⟨222, .multiply, .work 2, .work 2, some (.work 0), false⟩,
  ⟨264, .addition, .work 2, .work 2, some (.work 1), false⟩,
  ⟨272, .inverse,  .work 1, .work 0, none, false⟩,
  ⟨284, .multiply, .input 1, .work 0, some (.work 3), false⟩
]

def atOffset (offset : Nat) : List Op :=
  ((List.range code.length).zip code).filterMap fun (idx, inst) =>
    if offset ≤ ((code.take idx).map Op.width).sum then some inst else none

theorem exact_sites : sites.map CallSite.offset = riscvCallOffsets := by decide +kernel

theorem prepare_code : ∀ site ∈ sites,
    (atOffset site.start).take (site.prepare.length + 1) = site.prepare ++ [site.call] := by
  decide +kernel

def conditional : Op → Bool
  | .core (.core (.core (.scalar ⟨.branch .., _⟩))) | .branchNonnegative .. => true
  | _ => false

def allBranches : List (Nat × Op) :=
  ((List.range code.length).zip code).filterMap fun (idx, inst) =>
    if conditional inst then some (((code.take idx).map Op.width).sum, inst) else none

theorem branch_code : allBranches =
    [(116, .core (scalar (.branch .ne 13 0 (-14#64)) 2)),
     (168, .core (scalar (.branch .ne 7 0 (-12#64)) 4)),
     (204, .core (scalar (.branch .ne 13 0 (-18#64)) 2)),
     (248, .core (scalar (.branch .ne 13 0 (-14#64)) 2)),
     (288, .core (scalar (.branch .eq 19 0 40#64) 4)),
     (322, .core (scalar (.branch .ne 13 0 (-24#64)) 2))] := by
  decide +kernel

end Crypto.BlsFp2Sqrt.RISCV64
