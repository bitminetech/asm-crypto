import Proofs.Poly1305.ARM64CallerFrame

set_option autoImplicit false
set_option maxRecDepth 18000
namespace Crypto.BlsMiller.ARM64

open Crypto.Poly1305.ARM64 (callerLeave leave_caller releaseLocals)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (restored_register restoreState savedRegister)
open Arm64 (State Instr)

def epilogue (frame : BitVec 12) : List Instr :=
  .moveWide .W64 .MOVZ .x0 0 0 :: callerLeave frame

structure Returned (entry before out : State) : Prop where
  status : out.readReg64 .x0 = 0#64
  link : out.pc = entry.readReg64 .lr
  stack : out.sp = entry.sp
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)
  memory : out.mem = before.mem

theorem restore (entry s : State) (frame : BitVec 12)
    (live : s.status = .Running) (stack : s.sp + frame.zeroExtend 64 = entry.sp - 96#64)
    (aligned : ((entry.sp - 96#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead
      (entry.sp - 96#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) 8 = true)
    (words : ∀ i : Fin 12, s.mem.read64 (entry.sp - 96#64 + BitVec.ofNat 64 ((8 : Nat) * i.val)) =
      entry.readReg64 (savedRegister i.val)) :
    Returned entry s (runDecoded (epilogue frame) s) := by
  let reset := Crypto.ChaCha20.ARM64.execute (.moveWide .W64 .MOVZ .x0 0 0) s
  have sp : reset.sp + frame.zeroExtend 64 = entry.sp - 96#64 := stack
  have eq : runDecoded (epilogue frame) s = restoreState (releaseLocals reset frame) 96#64 := by
    apply leave_caller reset frame
    · rw [sp]; exact aligned
    · intro i
      rw [sp]
      exact readable i
  have released : (releaseLocals reset frame).sp = entry.sp - 96#64 := sp
  have holds (i : Fin 12) :
      (releaseLocals reset frame).mem.read64
        ((releaseLocals reset frame).sp + BitVec.ofNat 64 ((8 : Nat) * i.val)) =
      entry.readReg64 (savedRegister i.val) := by
    rw [released]
    exact words i
  rw [eq]
  refine ⟨rfl, holds 1, ?_, live, fun i => (restored_register _ _ i).trans (holds i), rfl⟩
  change (releaseLocals reset frame).sp + 96#64 = entry.sp
  rw [released, BitVec.sub_add_cancel]

#print axioms restore

end Crypto.BlsMiller.ARM64
