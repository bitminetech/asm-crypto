import Proofs.Keccak256.RISCV64Final
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (address_delta memoryBytes32 write64_cells_outside)
open EthLib.Cryptography.Hash.Keccak
open EthLib.Base (byteAtOrZero)

def initializationCode : List Op := entryCode ++ zeroPrefix .state 25

theorem outer_fragments : checkFragment 0 entryCode = true ∧ checkFragment 0x53a returnCode = true := by
  decide +kernel

def payloadStart (cpu : CPU) (message : Crypto.Reference.ByteList) : Addr :=
  cpu.reg 10#5 + BitVec.ofNat 64 message.offset

structure CallEntry (base : Addr) (cpu : CPU) (message : Crypto.Reference.ByteList) : Prop where
  pc : cpu.pc = base
  input : EncodedByteList cpu.mem (cpu.reg 10#5) message
  fits : message.bytes.size < 2^64
  header : ∀ i : Fin 24, FrameOutside (frameBase cpu) (cpu.reg 10#5 + BitVec.ofNat 64 i.val)
  payload : ∀ i < message.bytes.size,
    FrameOutside (frameBase cpu) (payloadStart cpu message + BitVec.ofNat 64 i)
  table : ∀ i : Fin ROUNDS, cpu.mem.read64 (wordAddress (base + 0x560#64) i.val) = RC[i].toBitVec
  tableOutside : ∀ i : Fin ROUNDS, ∀ k : Fin 8, FrameOutside (frameBase cpu)
    (wordAddress (base + 0x560#64) i.val + BitVec.ofNat 64 k.val)

theorem entry_metadata_disjoint (cpu : CPU) (message : Crypto.Reference.ByteList)
    {base : Addr} (entry : CallEntry base cpu message) (n : Fin 2) (i j : Fin 8) :
    cpu.reg 10#5 + BitVec.ofNat 64 (8 * (n.val + 1)) + BitVec.ofNat 64 i.val ≠
      frameBase cpu + 424#64 + BitVec.ofNat 64 j.val := by
  have nn := n.isLt
  have ii := i.isLt
  have jj := j.isLt
  let byte : Fin 24 := ⟨8 * (n.val + 1) + i.val, by omega⟩
  have outside := entry.header byte
  change 432 ≤ (cpu.reg 10#5 + BitVec.ofNat 64 byte.val - frameBase cpu).toNat at outside
  intro hit
  have equality : cpu.reg 10#5 + BitVec.ofNat 64 byte.val =
      wordAddress (frameBase cpu) 53 + BitVec.ofNat 64 j.val := by
    simpa only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add, byte] using hit
  rw [equality, wordAddress_distance (frameBase cpu) (by decide) j] at outside
  omega

attribute [local irreducible] runRoundCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3400000 in
theorem initialize_call {base : Addr} (cpu : CPU) (message : Crypto.Reference.ByteList)
    (entry : CallEntry base cpu message) :
    let out := runRoundCode initializationCode cpu
    FullBlockEntry base (frameBase cpu) (payloadStart cpu message) (cpu.reg 11#5) message.bytes out 0 ∧
      (∀ p, FrameOutside (frameBase cpu) p → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu initializationCode := by
  let frame := frameBase cpu
  let input := payloadStart cpu message
  let entered := runRoundCode entryCode cpu
  obtain ⟨entryPc, entryStack, cursor, effects⟩ :=
    entry_effect base cpu entry.pc (entry_metadata_disjoint cpu message entry)
  have beginning : ZeroReady .state base entered 0 := ⟨entryPc, cursor, trivial⟩
  obtain ⟨zeroed, sp, memory, zerosPath⟩ := zero_prefix .state base entered beginning 25 (by decide)
  let initialized := runRoundCode (zeroPrefix .state 25) entered
  have stack : initialized.reg 2#5 = frame := sp.trans entryStack
  have contents : initialized.mem = Crypto.HMACSHA256.ARM64.writeWords entered.mem frame (fun _ => 0#64) 25 := by
    have enteringStack : entered.reg 2#5 = frame := entryStack
    change initialized.mem = Crypto.HMACSHA256.ARM64.writeWords entered.mem (entered.reg 2#5) (fun _ => 0#64) 25 at memory
    rw [enteringStack] at memory
    exact memory
  have metadata : entered.mem =
      ((((cpu.mem.write64 (wordAddress frame 53) (cpu.reg 11#5)).write64
        (wordAddress frame 50) input).write64 (wordAddress frame 51) (BitVec.ofNat 64 message.bytes.size)).write64
        (wordAddress frame 52) 0#64) := by
    simpa only [entry.input.offset, entry.input.count] using effects
  have keepCells (p : Addr) (external : FrameOutside frame p) : initialized.mem.cells p = cpu.mem.cells p := by
    change 432 ≤ (p - frame).toNat at external
    rw [contents, writeWords_outside _ _ _ _ _ (by omega), metadata]
    have window (i : Nat) (within : i < 54) : 8 ≤ (p - wordAddress frame i).toNat :=
      outside_word_of_distance (by omega) (by omega)
    rw [write64_cells_outside _ _ _ _ (window 52 (by decide)),
      write64_cells_outside _ _ _ _ (window 51 (by decide)),
      write64_cells_outside _ _ _ _ (window 50 (by decide)),
      write64_cells_outside _ _ _ _ (window 53 (by decide))]
  have keepWord (i : Nat) (fromMetadata : 50 ≤ i) (within : i < 54) :
      initialized.mem.read64 (wordAddress frame i) = entered.mem.read64 (wordAddress frame i) := by
    apply read64_eq_of_cells
    intro k
    rw [contents]
    apply writeWords_outside
    rw [wordAddress_distance frame (by omega : i < 2^61) k]
    omega
  have disjoint (i j : Nat) (hi : i < 54) (hj : j < 54) (separate : i ≠ j) (k l : Fin 8) :
      wordAddress frame i + BitVec.ofNat 64 k.val ≠ wordAddress frame j + BitVec.ofNat 64 l.val :=
    wordAddress_ne_of_bounds (by omega) (by omega) separate k l
  have head : AddressPath base cpu entryCode := fragment_path outer_fragments.1 (by simpa using entry.pc)
  have path : AddressPath base cpu initializationCode := head.append zerosPath
  simp only [initializationCode, runRoundCode_append]
  change FullBlockEntry base frame input _ message.bytes initialized 0 ∧ _
  refine ⟨⟨zeroed.pc, stack, ?_, ?_, ?_, ?_, ?_, entry.payload, ?_, entry.tableOutside, ?_⟩, keepCells, path⟩
  · change initialized.mem.read64 (wordAddress frame 50) = _
    rw [keepWord 50 (by decide) (by decide), metadata,
      readWord_write_outside _ _ _ _ (disjoint 50 52 (by decide) (by decide) (by decide)),
      readWord_write_outside _ _ _ _ (disjoint 50 51 (by decide) (by decide) (by decide)),
      readWord_write_same]
    simp
  · change initialized.mem.read64 (wordAddress frame 51) = _
    rw [keepWord 51 (by decide) (by decide), metadata,
      readWord_write_outside _ _ _ _ (disjoint 51 52 (by decide) (by decide) (by decide)),
      readWord_write_same]
    simp
  · change initialized.mem.read64 (wordAddress frame 52) = _
    rw [keepWord 52 (by decide) (by decide), metadata, readWord_write_same]
  · change initialized.mem.read64 (wordAddress frame 53) = _
    rw [keepWord 53 (by decide) (by decide), metadata,
      readWord_write_outside _ _ _ _ (disjoint 53 52 (by decide) (by decide) (by decide)),
      readWord_write_outside _ _ _ _ (disjoint 53 51 (by decide) (by decide) (by decide)),
      readWord_write_outside _ _ _ _ (disjoint 53 50 (by decide) (by decide) (by decide)),
      readWord_write_same]
  · intro off inside
    have same : initialized.mem.read8 (input + BitVec.ofNat 64 off) =
      cpu.mem.read8 (input + BitVec.ofNat 64 off) := by
      have cells := keepCells (input + BitVec.ofNat 64 off) (entry.payload off inside)
      simp only [Arm64.Memory.read8, cells]
    rw [same]
    change cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 message.offset + BitVec.ofNat 64 off) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have bytes := entry.input.bytes ⟨off, inside⟩
    change _ = (message.bytes[off]!).toBitVec at bytes
    rw [getElem!_pos message.bytes off inside] at bytes
    simpa only [byteAtOrZero, dif_pos inside] using bytes
  · intro i
    rw [← entry.table i]
    exact read64_eq_of_cells _ (fun k => keepCells _ (entry.tableOutside i k))
  · rw [afterBlocks_zero]
    apply stateLane_ext
    intro i within
    rw [stackLanes, stateLane_ofLanes _ within]
    have cleared : initialized.mem.read64 (wordAddress frame i) = 0#64 := by
      rw [contents]
      exact writeWords_word _ _ _ _ _ within (by decide)
    have zero : stateLane State.zero i = 0 := by
      have laneMap : State.zero = ofLanes (fun _ => 0) := rfl
      rw [laneMap, stateLane_ofLanes _ within]
    simp [readWord, cleared, zero]

def callCode (code : List Op) (message : ByteArray) : List Op :=
  initializationCode ++ fullBlocksCode code (message.size / RATE_256) ++
    finalBlockCode code (message.size % RATE_256) ++ returnCode

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3400000 in
theorem decoded_call_matches {base : Addr} {code : List Op} (identified : roundCode = some code)
    (cpu : CPU) (message : Crypto.Reference.ByteList) (entry : CallEntry base cpu message) :
    let out := runRoundCode (callCode code message.bytes) cpu
    out.reg 10#5 = 0#64 ∧ out.reg 2#5 = cpu.reg 2#5 ∧
      memoryBytes32 out.mem (cpu.reg 11#5) = (keccak256 message.bytes).map UInt8.toBitVec ∧
      (∀ p, FrameOutside (frameBase cpu) p → 32 ≤ (p - cpu.reg 11#5).toNat → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (callCode code message.bytes) := by
  obtain ⟨starting, prior, head⟩ := initialize_call cpu message entry
  obtain ⟨remainder, continued, loops⟩ := run_full_blocks identified _ message.bytes entry.fits starting
    (message.bytes.size / RATE_256) (by omega)
  obtain ⟨final, finalPath, _⟩ := run_final_block identified _ message.bytes remainder
  have exitPath := fragment_path outer_fragments.2 final.pc
  have path : AddressPath base cpu (callCode code message.bytes) := by
    unfold callCode
    refine ((head.append loops).append ?_).append ?_
    · rw [runRoundCode_append]; exact finalPath
    · simp only [runRoundCode_append]; exact exitPath
  obtain ⟨status, stack, _, digest, preserved⟩ := squeeze_return final
  simp only [callCode, runRoundCode_append]
  refine ⟨status, ?_, digest, ?_, path⟩
  · rw [stack, frameBase, BitVec.add_assoc]
    simp only [show (0xfffffffffffffe50#64 : Addr) + 432#64 = 0#64 by decide +kernel, BitVec.add_zero]
  · intro p field outside
    exact (preserved p field outside).trans ((continued p field).trans (prior p field))

end Crypto.Keccak256.RISCV64
