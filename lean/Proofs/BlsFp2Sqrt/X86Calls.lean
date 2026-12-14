import Proofs.BlsFp2Sqrt.X86Code

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86

inductive FieldRoutine where
  | multiply | addition | power | inverse
  deriving DecidableEq

def FieldRoutine.delta : FieldRoutine → Int
  | .multiply => x86MulDelta
  | .addition => x86AddDelta
  | .power => powerDelta
  | .inverse => x86InverseDelta

inductive Pointer where
  | input (coefficient : Fin 2)
  | work (slot : Fin 4)
  | sqrtExponent
  deriving DecidableEq

def Pointer.arg (reg : GPR) : Pointer → Instr
  | .input lane => ⟨.lea .q reg { base := some .rbp, disp := BitVec.ofNat 64 (48 * lane.val) }, 4⟩
  | .work lane =>
    ⟨.lea .q reg { base := some .rsp, disp := BitVec.ofNat 64 (48 * lane.val) },
      if lane.val = 0 then 4 else if lane.val = 3 then 8 else 5⟩
  | .sqrtExponent => ⟨.lea .q reg { base := some .r14 }, 3⟩

structure CallSite where
  offset : Nat
  routine : FieldRoutine
  firstArg : Pointer
  secondArg : Pointer
  thirdArg : Option Pointer
  half : Bool := false

def CallSite.prepare (site : CallSite) : List Instr :=
  if site.half then
    [site.firstArg.arg .rdi, (Pointer.work 1).arg .rdx,
      ⟨.lea .q .rsi { ripRel := true, disp := BitVec.ofInt 64 (x86HalfDelta - site.offset) }, 7⟩]
  else
    [site.firstArg.arg .rdi, site.secondArg.arg .rsi] ++
      site.thirdArg.toList.map (Pointer.arg .rdx)

def CallSite.call (site : CallSite) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (site.routine.delta - site.offset - 5))), 5⟩

def CallSite.start (site : CallSite) : Nat := site.offset - (site.prepare.map Instr.len).sum

def sites : List CallSite := [
  ⟨43, .multiply, .input 0, .input 0, some (.work 2), false⟩,
  ⟨60, .multiply, .input 1, .input 1, some (.work 0), false⟩,
  ⟨79, .addition, .work 2, .work 0, some (.work 1), false⟩,
  ⟨96,  .power,    .work 1, .sqrtExponent, some (.work 0), false⟩,
  ⟨114, .multiply, .work 0, .work 0, some (.work 2), false⟩,
  ⟨179, .addition, .input 0, .work 0, some (.work 2), false⟩,
  ⟨201, .multiply, .work 2, .work 2, some (.work 1), true⟩,
  ⟨354, .power,    .work 1, .sqrtExponent, some (.work 2), false⟩,
  ⟨373, .multiply, .work 2, .work 2, some (.work 0), false⟩,
  ⟨439, .addition, .work 2, .work 2, some (.work 1), false⟩,
  ⟨453, .inverse,  .work 1, .work 0, none, false⟩,
  ⟨474, .multiply, .input 1, .work 0, some (.work 3), false⟩
]

def atOffset (offset : Nat) : List Instr :=
  ((List.range code.length).zip code).filterMap fun (idx, inst) =>
    if offset ≤ ((code.take idx).map Instr.len).sum then some inst else none

theorem exact_sites : sites.map CallSite.offset = x86CallOffsets := by decide +kernel

theorem prepare_code : ∀ site ∈ sites,
    (atOffset site.start).take (site.prepare.length + 1) = site.prepare ++ [site.call] := by
  cases build with | mk adx => cases adx <;> decide +kernel

end Crypto.BlsFp2Sqrt.X86_64
