import Proofs.SHA512OneShot.RISCV64FinalizeBody
import Proofs.SHA512OneShot.RISCV64UpdateABI
import Proofs.SHA512Block.RISCV64SeedFinalizeABI

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute callerLeave callerEnter caller_enter_saved caller_enter_execution caller_return_memory savedBase)
open Crypto.SHA512Block.RISCV64 (seedFinalizeEntered seedFinalizeEntered_stack seedFinalizeStatus
  seedFinalizeStatus_effect seedFinalizeEntered_register seedBuffer outsideFrame wordOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Reference.SHA512Block (Block)

def runFinalize (s : CPU) (n : Nat) :=
  execute (callerLeave 0) (execute seedFinalizeStatus (finalBody (seedFinalizeEntered s) n))

structure FinalABIInput (s : CPU) (n : Nat) : Prop where
  returnEven : (s.reg 1#5).toNat % 2 = 0
  slots : ∀ i : Fin 13, ∀ j : Fin 8,
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    let entry := seedFinalizeEntered s
    (112 ≤ n → outsideFrame (padExtraEntry (padBlock entry n)) p) ∧
    outsideFrame (digestCall (finalLengthEntry entry n)) p ∧
    128 ≤ (p - seedBuffer entry).toNat ∧
    64 ≤ (p - entry.reg 10#5).toNat ∧ 64 ≤ (p - entry.reg 11#5).toNat

private theorem finalEntry_saved (s : CPU) (i : Fin 13) :
    (seedFinalizeEntered s).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register := caller_enter_saved s 0 i

private theorem finalEntry_mem (s : CPU) : (seedFinalizeEntered s).mem = (execute (callerEnter 0) s).mem := rfl

attribute [local irreducible] finalBody seedFinalizeEntered

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem runFinalize_abi (s : CPU) (count : BitVec 64) (first last : Block)
    (input : FinalBodyInput (seedFinalizeEntered s) count first last)
    (frame : FinalABIInput s (count.toNat % 128)) :
    CallABIResult s (runFinalize s (count.toNat % 128)) ∧
    ∀ i : Fin 64, (runFinalize s (count.toNat % 128)).mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) =
      (finalHash (count.toNat % 128)
        (contextHash (seedFinalizeEntered s) (s.reg 10#5)) first last).bytes[i.val].toBitVec := by
  let entry := seedFinalizeEntered s
  let out := finalBody entry (count.toNat % 128)
  have effect := finalBody_result entry count first last input
  have sp : out.reg 2#5 = savedBase s := effect.stack.trans (seedFinalizeEntered_stack s)
  have savedCells (i : Fin 13) (j : Fin 8) :
      out.mem.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) =
      entry.mem.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) := by
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    have grant := frame.slots i j
    have shared : out.mem.cells p = entry.mem.cells p :=
      finalBody_outside entry count first last input p grant.1 grant.2.1 grant.2.2.1 grant.2.2.2.1 grant.2.2.2.2
    exact shared
  have old (i : Fin 13) : entry.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register :=
    finalEntry_saved s i
  have words := savedWords s entry.mem out.mem old savedCells
  have abi : CallABIResult s (runFinalize s (count.toNat % 128)) := restoreCall_abi s out sp words frame.returnEven
  refine ⟨abi, ?_⟩
  intro i
  have addr : entry.reg 11#5 = s.reg 11#5 := seedFinalizeEntered_register s 11#5 (by decide)
  have hash : entry.reg 10#5 = s.reg 10#5 := seedFinalizeEntered_register s 10#5 (by decide)
  have epilogue : (runFinalize s (count.toNat % 128)).mem = out.mem :=
    (caller_return_memory 0 (execute seedFinalizeStatus out)).trans (seedFinalizeStatus_effect out).2.2.1
  have bytes := effect.digest i
  rw [addr, hash] at bytes
  rw [epilogue]
  exact bytes

private def completeFinalize (s : CPU) :=
  execute (callerLeave 0) (execute seedFinalizeStatus s)

structure FinalizeFrameAt (entry out : CPU) (p : Addr) : Prop where
  cell : out.mem.cells p = entry.mem.cells p

private theorem completeFinalize_frame (entry saved body : CPU) (p : Addr)
    (middle : body.mem.cells p = saved.mem.cells p)
    (opening : saved.mem.cells p = entry.mem.cells p) :
    FinalizeFrameAt entry (completeFinalize body) p := by
  have returning := (caller_return_memory 0 (execute seedFinalizeStatus body)).trans
    (seedFinalizeStatus_effect body).2.2.1
  exact ⟨(congrArg (fun m => m.cells p) returning).trans (middle.trans opening)⟩

private theorem finalSave_cells (s : CPU) (p : Addr) (saved : 104 ≤ (p - savedBase s).toNat) :
    (seedFinalizeEntered s).mem.cells p = s.mem.cells p := by
  rw [finalEntry_mem, (caller_enter_execution s 0).2.2]
  exact writeWords_outside _ _ _ 13 p saved

set_option maxRecDepth 8192 in
theorem runFinalize_outside (s : CPU) (count : BitVec 64) (first last : Block)
    (input : FinalBodyInput (seedFinalizeEntered s) count first last)
    (p : Addr) (saved : 104 ≤ (p - savedBase s).toNat)
    (firstFrame : 112 ≤ count.toNat % 128 →
      outsideFrame (padExtraEntry (padBlock (seedFinalizeEntered s) (count.toNat % 128))) p)
    (lastFrame : outsideFrame (digestCall (finalLengthEntry (seedFinalizeEntered s) (count.toNat % 128))) p)
    (buffer : 128 ≤ (p - seedBuffer (seedFinalizeEntered s)).toNat)
    (hash : 64 ≤ (p - (seedFinalizeEntered s).reg 10#5).toNat)
    (digest : 64 ≤ (p - (seedFinalizeEntered s).reg 11#5).toNat) :
    FinalizeFrameAt s (runFinalize s (count.toNat % 128)) p :=
  completeFinalize_frame s (seedFinalizeEntered s) (finalBody (seedFinalizeEntered s) (count.toNat % 128)) p
    (finalBody_outside (seedFinalizeEntered s) count first last input p firstFrame lastFrame buffer hash digest)
    (finalSave_cells s p saved)

end Crypto.SHA512OneShot.RISCV64
