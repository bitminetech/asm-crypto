import Proofs.SHA512OneShot.RISCV64UpdateData
import Proofs.SHA512Block.RISCV64SeedUpdateABI

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Reference.SHA512Block (Block)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

def updateBody (s : CPU) (n tail : Nat) := copyEnd (seedUpdateBeforeBlocks (seedUpdateEntered s)) n tail
def updateStatus (s : CPU) (n tail : Nat) := execute seedFinalizeStatus (updateBody s n tail)
def runUpdate (s : CPU) (n tail : Nat) := execute (callerLeave 0) (updateStatus s n tail)

structure UpdateABIInput (s : CPU) (blocks : List Block) : Prop where
  empty : (seedUpdateEntered s).mem.read64 (contextCount (seedUpdateEntered s)) = 0#64
  ready : blocks ≠ [] → CompressorInput (fullCall (seedUpdateBeforeBlocks (seedUpdateEntered s))) blocks
  saveSlots : ∀ i : Fin 13, ∀ j : Fin 8,
    let a := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    let data := seedUpdateBeforeBlocks (seedUpdateEntered s)
    let tail := (data.reg 18#5).toNat % 128
    (blocks ≠ [] → outsideFrame (fullCall data) a) ∧
    64 ≤ (a - data.reg 8#5).toNat ∧ tail ≤ (a - (data.reg 8#5 + 72#64)).toNat ∧
    8 ≤ (a - contextCount (seedUpdateEntered s)).toNat
  copyApart :
    let data := seedUpdateBeforeBlocks (seedUpdateEntered s)
    ∀ i < (data.reg 18#5).toNat % 128, (data.reg 18#5).toNat % 128 ≤
      (data.reg 9#5 + BitVec.ofNat 64 (128 * blocks.length + i) - (data.reg 8#5 + 72#64)).toNat
  returnEven : (s.reg 1#5).toNat % 2 = 0

structure CallABIResult (s out : CPU) : Prop where
  stack : out.reg 2#5 = s.reg 2#5
  returns : out.pc = s.reg 1#5
  status : out.reg 10#5 = 0#64
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register

theorem restoreCall_abi (s body : CPU)
    (stack : body.reg 2#5 = savedBase s)
    (copied : ∀ i : Fin 13, body.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register)
    (returnEven : (s.reg 1#5).toNat % 2 = 0) :
    CallABIResult s (execute (callerLeave 0) (execute seedFinalizeStatus body)) := by
  let before := execute seedFinalizeStatus body
  have status := seedFinalizeStatus_effect body
  have sp : before.reg 2#5 = savedBase s := status.2.1.trans stack
  have slots (i : Fin 13) : before.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register :=
    (congrArg (fun m => m.read64 (savedBase s + wordOffset i.val)) status.2.2.1).trans (copied i)
  change CallABIResult s (execute (callerLeave 0) before)
  refine ⟨?_, ?_, (callerLeave_keeps_status before 0).trans status.1, ?_⟩
  · rw [caller_return_stack, sp, savedBase]
    exact BitVec.sub_add_cancel _ _
  · rw [caller_return_pc, sp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have link : before.mem.read64 (savedBase s) = s.reg 1#5 := by simpa [wordOffset] using slots 0
    rw [link]
    exact align_link _ returnEven
  · intro i
    have all : frameSlots = (List.range 13).map frameSlot := by decide +kernel
    have present : frameSlot i.val ∈ frameSlots := by
      rw [all]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    rw [caller_return_slot 0 before _ present, frameSlotAddress, sp, savedOffset, frameSlot_index i, Nat.zero_add]
    exact slots i

theorem savedWords (s : CPU) (old new : Arm64.Memory)
    (before : ∀ i : Fin 13, old.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register)
    (cells : ∀ i : Fin 13, ∀ j : Fin 8, new.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) =
      old.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val))
    (i : Fin 13) : new.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register :=
  (read64_eq_of_cells _ (cells i)).trans (before i)

theorem updateEntered_stack (s : CPU) : (seedUpdateEntered s).reg 2#5 = savedBase s := by
  exact seedFinalizeEntered_stack s

attribute [local irreducible] seedUpdateBeforeBlocks seedUpdateEntered copyEnd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem runUpdate_abi (s : CPU) (blocks : List Block) (ready : UpdateABIInput s blocks)
    (count : (seedUpdateBeforeBlocks (seedUpdateEntered s)).reg 18#5 >>> 7 = BitVec.ofNat 64 blocks.length) :
    CallABIResult s (runUpdate s blocks.length (((seedUpdateBeforeBlocks (seedUpdateEntered s)).reg 18#5).toNat % 128)) := by
  let entry := seedUpdateEntered s
  let data := seedUpdateBeforeBlocks entry
  let length := entry.mem.read64 (entry.reg 11#5 + 16#64)
  let tail := (data.reg 18#5).toNat % 128
  let out := updateBody s blocks.length tail
  have effect := emptyUpdate_effect entry length ready.empty rfl
  have body := updateData_effect data blocks count ready.ready ready.copyApart
  have sp : out.reg 2#5 = savedBase s := body.stack.trans (effect.stack.trans (updateEntered_stack s))
  have old (i : Fin 13) : entry.mem.read64 (savedBase s + wordOffset i.val) = s.reg (frameSlot i.val).register := by
    rw [show entry = seedUpdateEntered s from rfl, seedUpdateEntered]
    exact caller_enter_saved s 0 i
  have known (i : Fin 13) (j : Fin 8) :
      out.mem.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) =
        entry.mem.cells (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) := by
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    have grant := ready.saveSlots i j
    have bodyFrame : out.mem.cells p = data.mem.cells p := body.frame p
      (fun nz => grant.1 (fun empty => nz (by simp [empty]))) grant.2.1 grant.2.2.1
    have scratch : data.mem.cells p = (entry.mem.write64 (entry.reg 10#5 + 64#64) length).cells p :=
      congrArg (fun mem => mem.cells p) effect.memory
    exact bodyFrame.trans (scratch.trans (Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ grant.2.2.2))
  have saved := savedWords s entry.mem out.mem old known
  exact restoreCall_abi s out sp saved ready.returnEven

end Crypto.SHA512OneShot.RISCV64
