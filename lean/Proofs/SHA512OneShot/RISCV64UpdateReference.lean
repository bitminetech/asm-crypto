import Proofs.SHA512OneShot.RISCV64UpdateABI
import Proofs.HMACSHA256.EncodedByteList
import Reference.SHA512PaddingLayout

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute callerLeave caller_return_memory)
open Crypto.SHA512Block.RISCV64 (seedUpdateEntered seedUpdateBeforeBlocks seedUpdateInput
  seedFinalizeStatus seedFinalizeStatus_effect contextCount contextBuffer wordOffset outsideFrame)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Block State compress)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length remainder remainder_size remainder_byte
  stateWords_injective)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords)
open Crypto.ARM64.Imported (read8_of_cell write64_cells_outside)

structure UpdateReferenceInput (s : CPU) (message : ByteList) : Prop where
  layout : message.WellFormed
  lengthFit : message.bytes.size < 2 ^ 64
  descriptor : EncodedByteList (seedUpdateEntered s).mem ((seedUpdateEntered s).reg 11#5) message
  abi : UpdateABIInput s (messageBlocks message.bytes.data)
  countOutside : ∀ j : Fin 8, messageBlocks message.bytes.data ≠ [] →
    outsideFrame (fullCall (seedUpdateBeforeBlocks (seedUpdateEntered s)))
      (contextCount (seedUpdateEntered s) + BitVec.ofNat 64 j.val)
  tailOutside : ∀ i < message.bytes.size % 128,
    let state := seedUpdateEntered s
    let p := seedUpdateInput state + BitVec.ofNat 64 (128 * (message.bytes.size / 128) + i)
    (messageBlocks message.bytes.data ≠ [] →
      outsideFrame (fullCall (seedUpdateBeforeBlocks state)) p) ∧
    64 ≤ (p - state.reg 10#5).toNat ∧ 8 ≤ (p - contextCount state).toNat

def messageUpdate (s : CPU) (message : ByteList) :=
  runUpdate s (messageBlocks message.bytes.data).length (message.bytes.size % 128)

structure UpdateReferenceResult (s out : CPU) (message : ByteList) : Prop where
  abi : CallABIResult s out
  count : out.mem.read64 (contextCount (seedUpdateEntered s)) = BitVec.ofNat 64 message.bytes.size
  hash : contextHash out ((seedUpdateEntered s).reg 10#5) =
    (messageBlocks message.bytes.data).foldl (fun state block => compress block state)
      (contextHash (seedUpdateEntered s) ((seedUpdateEntered s).reg 10#5))
  tail : MessageBytes out.mem (contextBuffer (seedUpdateEntered s)) (remainder message.bytes.data)

private theorem cancelBase (base a b : Addr) : base + a - (base + b) = a - b := by
  rw [← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel]

attribute [local irreducible] copyEnd runUpdateBlocks seedUpdateBeforeBlocks contextHash messageBlocks

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem messageUpdate_reference (s : CPU) (message : ByteList) (input : UpdateReferenceInput s message) :
    UpdateReferenceResult s (messageUpdate s message) message := by
  let entry := seedUpdateEntered s
  let data := seedUpdateBeforeBlocks entry
  let blocks := messageBlocks message.bytes.data
  let tail := message.bytes.size % 128
  let body := updateBody s blocks.length tail
  let out := messageUpdate s message
  let bytes := BitVec.ofNat 64 message.bytes.size
  have init := emptyUpdate_effect entry bytes input.abi.empty input.descriptor.count
  have blockCount : data.reg 18#5 >>> 7 = BitVec.ofNat 64 blocks.length := by
    rw [show data.reg 18#5 = bytes from init.bytes]
    exact fullBlocks message input.lengthFit
  have tailCount : (data.reg 18#5).toNat % 128 = tail := by
    rw [show data.reg 18#5 = bytes from init.bytes, show bytes.toNat = _ from
      BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt input.lengthFit)]
  have core := updateData_effect data blocks blockCount input.abi.ready input.abi.copyApart
  rw [tailCount] at core
  have abi := runUpdate_abi s blocks input.abi blockCount
  rw [tailCount] at abi
  have returnedMemory : out.mem = body.mem :=
    (caller_return_memory 0 (execute seedFinalizeStatus body)).trans (seedFinalizeStatus_effect body).2.2.1
  have ctx : data.reg 8#5 = entry.reg 10#5 := init.context
  have changed : data.mem = entry.mem.write64 (contextCount entry) bytes := init.memory
  refine ⟨abi, ?_, ?_, ?_⟩
  · have preserveCount : body.mem.read64 (contextCount entry) = data.mem.read64 (contextCount entry) := by
      apply read64_eq_of_cells
      intro j
      have position : contextCount entry + BitVec.ofNat 64 j.val - data.reg 8#5 = 64#64 + BitVec.ofNat 64 j.val := by
        rw [ctx, contextCount, BitVec.add_assoc, BitVec.add_comm (entry.reg 10#5), BitVec.add_sub_cancel]
      have beyond : contextCount entry + BitVec.ofNat 64 j.val - (data.reg 8#5 + 72#64) =
          64#64 + BitVec.ofNat 64 j.val - 72#64 := by rw [ctx, contextCount, BitVec.add_assoc, cancelBase]
      apply core.frame
      · intro nonzero
        exact input.countOutside j (fun empty => nonzero (by simp [blocks, empty]))
      · rw [position]
        exact (show ∀ j : Fin 8, 64 ≤ (64#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) j
      · rw [beyond]
        exact (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 128))).trans
          ((show ∀ j : Fin 8, 128 ≤ (64#64 + BitVec.ofNat 64 j.val - 72#64).toNat by decide +kernel) j)
    rw [returnedMemory, preserveCount, changed]
    simpa [writeWords] using writeWords_word entry.mem (contextCount entry) (fun _ => bytes) 1 0 (by decide) (by decide)
  · have initial : contextHash data (data.reg 8#5) = contextHash entry (entry.reg 10#5) := by
      apply stateWords_injective
      apply Vector.ext
      intro i part
      let j : Fin 8 := ⟨i, part⟩
      change (contextHash data (data.reg 8#5)).words.get j = (contextHash entry (entry.reg 10#5)).words.get j
      rw [contextHash_word, contextHash_word, ctx, changed]
      apply read64_eq_of_cells
      intro k
      apply write64_cells_outside
      rw [contextCount, BitVec.add_assoc, cancelBase]
      exact (show ∀ j k : Fin 8, 8 ≤ (wordOffset j.val + BitVec.ofNat 64 k.val - 64#64).toNat by decide +kernel) j k
    apply stateWords_injective
    apply Vector.ext
    intro j part
    let i : Fin 8 := ⟨j, part⟩
    change (contextHash out (entry.reg 10#5)).words.get i =
      (blocks.foldl (fun state block => compress block state) (contextHash entry (entry.reg 10#5))).words.get i
    have hashAddress : body.mem.read64 (entry.reg 10#5 + wordOffset i.val) =
        body.mem.read64 (data.reg 8#5 + wordOffset i.val) :=
      congrArg (fun a => body.mem.read64 (a + wordOffset i.val)) ctx.symm
    rw [contextHash_word, returnedMemory, hashAddress]
    have chain := runUpdateBlocks_digest data blocks input.abi.ready i
    rw [initial] at chain
    have early : body.mem.read64 (data.reg 8#5 + wordOffset i.val) =
        (runUpdateBlocks blocks.length data).mem.read64 (data.reg 8#5 + wordOffset i.val) := core.digest i
    have folded := early.trans chain
    exact folded
  · intro i fit
    have insideTail : i < tail := by simpa [tail, remainder_size] using fit
    have insideMessage : message.bytes.size / 128 * 128 + i < message.bytes.size := by
      have split := Nat.mod_add_div message.bytes.size 128
      change i < message.bytes.size % 128 at insideTail
      omega
    have addr : data.reg 9#5 + BitVec.ofNat 64 (128 * blocks.length + i) =
        seedUpdateInput entry + BitVec.ofNat 64 (128 * (message.bytes.size / 128) + i) := by
      rw [show data.reg 9#5 = _ from init.source, show blocks.length = _ from messageBlocks_length message.bytes.data]
      rfl
    have payload : seedUpdateInput entry = entry.reg 11#5 + BitVec.ofNat 64 message.offset := by
      rw [seedUpdateInput, input.descriptor.offset]
    have separated := input.tailOutside i insideTail
    have stored : body.mem.read8 (data.reg 8#5 + 72#64 + BitVec.ofNat 64 i) =
        (runUpdateBlocks blocks.length data).mem.read8 (data.reg 9#5 + BitVec.ofNat 64 (128 * blocks.length + i)) :=
      core.contents i insideTail
    have persisted := runUpdateBlocks_outside data blocks input.abi.ready
      (seedUpdateInput entry + BitVec.ofNat 64 (128 * (message.bytes.size / 128) + i)) separated.1
      ((congrArg (fun a : Addr => 64 ≤ (_ - a).toNat) ctx).mpr separated.2.1)
    have initial := write64_cells_outside entry.mem (contextCount entry)
      (seedUpdateInput entry + BitVec.ofNat 64 (128 * (message.bytes.size / 128) + i)) bytes separated.2.2
    have byte : out.mem.read8 (contextBuffer entry + BitVec.ofNat 64 i) =
        entry.mem.read8 (seedUpdateInput entry + BitVec.ofNat 64 (128 * (message.bytes.size / 128) + i)) := by
      rw [returnedMemory, contextBuffer, ← ctx, stored, addr]
      have changedCell := congrArg
        (fun m : Arm64.Memory => m.cells (seedUpdateInput entry + BitVec.ofNat 64 (128 * (message.bytes.size / 128) + i))) changed
      exact read8_of_cell _ (persisted.trans (changedCell.trans initial))
    have index : 128 * (message.bytes.size / 128) + i = message.bytes.size / 128 * 128 + i := by omega
    rw [byte, payload, index, BitVec.add_assoc, ← BitVec.ofNat_add,
      input.descriptor.bytes ⟨_, insideMessage⟩]
    have ref := remainder_byte message.bytes.data i fit
    rw [getElem!_pos (remainder message.bytes.data) i fit, getElem!_pos message.bytes.data _ insideMessage] at ref
    rw [ref]
    exact congrArg UInt8.ofBitVec (congrArg UInt8.toBitVec (getElem!_pos message.bytes _ insideMessage))

end Crypto.SHA512OneShot.RISCV64
