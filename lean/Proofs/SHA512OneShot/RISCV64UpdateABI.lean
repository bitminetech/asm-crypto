import Proofs.SHA512OneShot.RISCV64UpdateData
import Proofs.SHA512Block.RISCV64SeedUpdateABI
import Proofs.SHA512OneShot.RISCV64CallABI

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
