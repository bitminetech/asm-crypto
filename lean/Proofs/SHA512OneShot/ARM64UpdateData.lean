import Proofs.SHA512OneShot.ARM64UpdateBlocks
import Proofs.SHA512OneShot.ARM64TailCopy

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Block Word compress)
open Crypto.Reference.SHA512Digest (stateWords_injective tailCount)
open Crypto.SHA512Block.ARM64 (inputHash hashAddress seedCopyTest seedCopyTest_effect)

def updateBody (s : Arm64.State) (blocks : List Block) :=
  copyBuffer (updateTailEntry blocks s) ((s.readReg64 .x21).toNat % 128)

structure UpdateDataInput (s : Arm64.State) (blocks : List Block) : Prop where
  compressed : UpdateBlockInput s blocks
  read : ∀ i : Fin ((s.readReg64 .x21).toNat % 128),
    (updateTailEntry blocks s).mem.canRead
      (s.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i.val) 1 = true
  write : ∀ i : Fin ((s.readReg64 .x21).toNat % 128),
    (updateTailEntry blocks s).mem.canWrite (s.readReg64 .x19 + 72#64 + BitVec.ofNat 64 i.val) 1 = true
  tailSource : ∀ i : Fin ((s.readReg64 .x21).toNat % 128),
    let p := s.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i.val
    (blocks ≠ [] → 640 ≤ (p - (s.sp - 640#64)).toNat) ∧ 64 ≤ (p - s.readReg64 .x19).toNat ∧
      (s.readReg64 .x21).toNat % 128 ≤ (p - (s.readReg64 .x19 + 72#64)).toNat

structure UpdateDataResult (s out : Arm64.State) (blocks : List Block) : Prop where
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 52#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  digest : updateHash out = blocks.foldl (fun h b => compress b h) (updateHash s)
  tail : ∀ i : Fin ((s.readReg64 .x21).toNat % 128),
    out.mem.read8 (s.readReg64 .x19 + 72#64 + BitVec.ofNat 64 i.val) =
      s.mem.read8 (s.readReg64 .x20 + (BitVec.ofNat 64 blocks.length <<< 7) + BitVec.ofNat 64 i.val)
  outside : ∀ p, (blocks ≠ [] → 640 ≤ (p - (s.sp - 640#64)).toNat) →
    64 ≤ (p - s.readReg64 .x19).toNat → (s.readReg64 .x21).toNat % 128 ≤ (p - (s.readReg64 .x19 + 72#64)).toNat →
      out.mem.cells p = s.mem.cells p

private theorem read19_test (s : Arm64.State) :
    (runDecoded seedCopyTest s).readReg64 .x19 = s.readReg64 .x19 := by
  change (runDecoded seedCopyTest s).regs.regs 19#5 = s.regs.regs 19#5
  rw [(seedCopyTest_effect s).regs]

private theorem copyCannotTouchHash (ctx : Word) (i j : Fin 8) :
    128 ≤ (ctx + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (ctx + 72#64)).toNat := by
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm ctx, BitVec.add_sub_cancel]
  exact (show ∀ i j : Fin 8,
    128 ≤ ((BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - 72#64).toNat by decide +kernel) i j

private theorem updateHash_word (u : Arm64.State) (i : Fin 8) : (updateHash u).words.get i =
    u.mem.read64 (u.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> rfl

set_option maxRecDepth 8192 in
theorem updateCopyGrants (s : Arm64.State) (blocks : List Block) (ready : UpdateDataInput s blocks) :
    CopyGrants (updateTailEntry blocks s) ((s.readReg64 .x21).toNat % 128) := by
  let entry := updateTailEntry blocks s
  let tail := (s.readReg64 .x21).toNat % 128
  have blocksDone := updateTailEntry_result s blocks ready.compressed
  have fits : tail < 128 := Nat.mod_lt _ (by decide)
  have index : entry.readReg64 .x10 = BitVec.ofNat 64 tail := by
    rw [show entry.readReg64 .x10 = _ from blocksDone.count]
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat]
    change tail = tail % 2^64
    exact (Nat.mod_eq_of_lt (by omega : tail < 2^64)).symm
  refine ⟨by omega, index, ?_, ?_, ?_⟩
  · intro i
    rw [show entry.readReg64 .x20 = _ from blocksDone.source]
    exact ready.read i
  · intro i
    rw [show entry.readReg64 .x11 = _ from blocksDone.target]
    exact ready.write i
  · intro i
    rw [show entry.readReg64 .x20 = _ from blocksDone.source, show entry.readReg64 .x11 = _ from blocksDone.target]
    exact (ready.tailSource i).2.2

set_option maxRecDepth 8192 in
theorem updateBody_result (s : Arm64.State) (blocks : List Block) (ready : UpdateDataInput s blocks) :
    UpdateDataResult s (updateBody s blocks) blocks := by
  let entry := updateTailEntry blocks s
  let tail := (s.readReg64 .x21).toNat % 128
  let copiedState := copyPrefix entry tail
  let out := updateBody s blocks
  have blocksDone := updateTailEntry_result s blocks ready.compressed
  have fits : tail < 128 := Nat.mod_lt _ (by decide)
  have access := updateCopyGrants s blocks ready
  have copied := copyPrefix_effect entry tail access tail (by omega)
  have copyData := copyBuffer_data entry tail access
  have closed := seedCopyTest_effect copiedState
  have context : out.readReg64 .x19 = s.readReg64 .x19 :=
    (read19_test copiedState).trans (copied.context.trans blocksDone.context)
  refine ⟨closed.stack.trans (copied.stack.trans blocksDone.stack), ?_, context, ?_, ?_, ?_⟩
  · change (copyBuffer entry tail).pc = _
    rw [copyData.1, show entry.pc = _ from blocksDone.cursor, BitVec.add_assoc]
    rfl
  · refine Eq.trans ?_ blocksDone.digest
    apply stateWords_injective
    apply Vector.ext
    intro j fit
    let i : Fin 8 := ⟨j, fit⟩
    change (updateHash out).words.get i = (updateHash entry).words.get i
    rw [updateHash_word, updateHash_word, context, show entry.readReg64 .x19 = _ from blocksDone.context]
    apply read64_eq_of_cells
    intro k
    apply copyData.2.2
    rw [show entry.readReg64 .x11 = _ from blocksDone.target]
    exact (Nat.le_of_lt fits).trans (copyCannotTouchHash _ i k)
  · intro i
    have value := copyData.2.1 i
    rw [show entry.readReg64 .x11 = _ from blocksDone.target, show entry.readReg64 .x20 = _ from blocksDone.source] at value
    have apart := ready.tailSource i
    exact value.trans (read8_of_cell _ (blocksDone.outside _ apart.1 apart.2.1))
  · intro p frame hash buffer
    exact (copyData.2.2 p (by rw [show entry.readReg64 .x11 = _ from blocksDone.target]; exact buffer)).trans
      (blocksDone.outside p frame hash)

end Crypto.SHA512OneShot.ARM64
