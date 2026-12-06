import Proofs.AES128GCMAD.RISCVTagSetup
import Proofs.AES128GCMAD.TagCheck

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded run_append observations data_grants_append)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack full_words_read64 full_words_value)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.Reference (gcmBlockValue gcmEncryptedPayload gcmTag gcmTagMatches gcmSuppliedTag aes128Expand)
open AES128GHASH.RV64 (fullWords)

def matched {base : Addr} (call : Invocation base) : Prop :=
  gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes

instance {base : Addr} (call : Invocation base) : Decidable (matched call) :=
  inferInstanceAs (Decidable (gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes))

def tagStart {base : Addr} (call : Invocation base) : Nat := call.sealed.offset + (call.sealed.bytes.size - 16)

def tagCompareCode : List Op := tagDifference ++ [tagBranch]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 13000000 in
private theorem tag_compare_code : checkFragment 0x1b0 tagCompareCode = true := by decide +kernel

private theorem tag_start_address {base : Addr} (call : Invocation base) {s : CPU}
    (payload : s.reg 23#5 = (ciphertextPayload call).base) (work : WorkRegisters call s) :
    tagAddress s = call.cpu.reg 12#5 + BitVec.ofNat 64 (tagStart call) := by
  have count : s.reg 22#5 = BitVec.ofNat 64 (call.sealed.bytes.size - 16) := by
    rw [← work.count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [tagAddress, payload, count]
  simp only [ciphertextPayload, regionSlice, inputBuffer, tagStart, BitVec.ofNat_add, BitVec.add_assoc]

private theorem supplied_value {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (hasTag : 16 ≤ call.sealed.bytes.size)
    (payload : s.reg 23#5 = (ciphertextPayload call).base) (work : WorkRegisters call s) :
    BitVec.append (Arm64.rev64 (s.mem.read64 (tagAddress s))) (Arm64.rev64 (s.mem.read64 (tagAddress s + 8#64))) =
      gcmBlockValue (suppliedTag call.sealed.bytes hasTag) := by
  have words : BitVec.append (Arm64.rev64 (s.mem.read64 (tagAddress s)))
      (Arm64.rev64 (s.mem.read64 (tagAddress s + 8#64))) = (fullWords s.mem (tagAddress s)).pack :=
    (full_words_read64 s.mem (tagAddress s)).symm
  rw [words, full_words_value, tag_start_address call payload work]
  congr 1
  apply Vector.ext
  intro i fits
  have original : call.sealed.bytes.size - 16 + i < call.sealed.bytes.size := by omega
  have read := (input_encoding_kept call path).bytes ⟨call.sealed.bytes.size - 16 + i, original⟩
  simp only [blockAt, Vector.getElem_ofFn]
  change UInt8.ofBitVec (s.mem.read8 (call.cpu.reg 12#5 + BitVec.ofNat 64 (tagStart call) + BitVec.ofNat 64 i)) =
    (call.sealed.bytes.extract (call.sealed.bytes.size - 16) call.sealed.bytes.size)[i]'(by
      have size := Crypto.Reference.gcmSuppliedTag_size call.sealed.bytes hasTag
      exact size.symm ▸ fits)
  rw [ByteArray.getElem_extract]
  have address : call.cpu.reg 12#5 + BitVec.ofNat 64 (tagStart call) + BitVec.ofNat 64 i =
      (inputBuffer call.cpu call.inputExtent).base + BitVec.ofNat 64 (call.sealed.offset + (call.sealed.bytes.size - 16 + i)) := by
    simp only [tagStart, inputBuffer, Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]
  rw [address, read, getElem!_pos call.sealed.bytes _ original]

private theorem tag_reads {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (hasTag : 16 ≤ call.sealed.bytes.size)
    (payload : s.reg 23#5 = (ciphertextPayload call).base) (work : WorkRegisters call s) (i : Nat) (fits : i < 16) :
    (Access.read (tagAddress s + BitVec.ofNat 64 i) .byte).permitted s.mem = true := by
  obtain ⟨_, _, header, limit⟩ := call.inputLayout
  have extent := call.inputSize
  have within : tagStart call + i + 1 ≤ call.inputExtent := by unfold tagStart; omega
  have valid := caller_region_read _ _ call.inputAccess.valid call.inputAccess.bytes (tagStart call + i) 1 within
  rw [tag_start_address call payload work]
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact path.keeps_read _ (by simpa only [inputBuffer] using valid)

private theorem tag_compare_grants (s : CPU)
    (allowed : ∀ i, i < 16 → (Access.read (tagAddress s + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    DataGrants tagCompareCode s := by
  let address := tagAddressOp.step s
  let low := runDecoded (loadTagWord 0) address
  let upper := xorTagLow.step low
  have start : address = (s.advance 4).put 7#5 (tagAddress s) := rfl
  obtain ⟨_, lowMemory, lowRegisters, _⟩ := load_tag_word_effect address 0
  have lowEffect : upper = (low.advance 4).put 5#5 (low.reg 5#5 ^^^ low.reg 28#5) := rfl
  have readLow : DataGrants (loadTagWord 0) address := by
    apply load_tag_word_grants
    intro offset _ fits
    unfold permittedTagByte
    rw [start, Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
    exact allowed _ (by omega)
  have readHigh : DataGrants (loadTagWord 8) upper := by
    apply load_tag_word_grants
    intro offset _ fits
    unfold permittedTagByte
    rw [lowEffect, Crypto.RISCV64.reg_put, if_neg (by decide), if_neg (by decide), Crypto.RISCV64.reg_advance,
      lowRegisters 7#5 (by decide) (by decide), Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, lowMemory,
      start, Crypto.RISCV64.reg_put, if_neg (by decide), if_pos rfl, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
    exact allowed _ fits
  unfold tagCompareCode tagDifference
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  change DataGrants (tagAddressOp :: (loadTagWord 0 ++ xorTagLow :: (loadTagWord 8 ++ [xorTagHigh, joinTagWords, tagFailure, tagBranch]))) s
  refine ⟨rfl, (data_grants_append ..).mpr ⟨readLow, ?_⟩⟩
  exact ⟨rfl, (data_grants_append ..).mpr ⟨readHigh, rfl, rfl, rfl, rfl, trivial⟩⟩

private theorem tag_compare_has_targets :
    tagCompareCode.all (fun op => !([2#5, 3#5, 4#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5].any
      fun r => op.registerTarget == some r)) = true := by decide +kernel

theorem tag_compare_kept (s : CPU) (r : Reg) (held : r ∈ ([2#5, 3#5, 4#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5] : List Reg)) :
    (runDecoded tagCompareCode s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op used changes
  have no := List.all_eq_true.mp tag_compare_has_targets op used
  have yes : ([2#5, 3#5, 4#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5] : List Reg).any
      (fun r => op.registerTarget == some r) = true :=
    List.any_eq_true.mpr ⟨r, held, by simp only [changes, beq_self_eq_true]⟩
  simp only [yes, Bool.not_true, Bool.false_eq_true] at no

structure TagChecked {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  next : s.pc = wrapperPC base (if matched call then 0x25a else 0x278)
  status : s.reg 10#5 = 3#64
  stack : s.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call s
  payload : s.reg 23#5 = (ciphertextPayload call).base
  material : PayloadMaterial call s

private theorem single (op : Op) (s : CPU) : runDecoded [op] s = op.step s := rfl

attribute [local irreducible] runDecoded tagDifference

set_option maxRecDepth 11000 in
set_option maxHeartbeats 2800000 in
theorem compare_tag_native {base : Addr} (call : Invocation base) {source s : CPU} {prior : List (List Access)}
    (history : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0x1b0) (hasTag : 16 ≤ call.sealed.bytes.size)
    (initial : HashState call source (authenticationValue call)) (loaded : TagRegisters source s)
    (expected : BitVec.append (Arm64.rev64 (s.reg 5#5)) (Arm64.rev64 (s.reg 6#5)) =
      gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes))) :
    let out := runDecoded tagCompareCode s
    Serial base s (observations tagCompareCode s) out ∧ TagChecked call out := by
  let out := runDecoded tagCompareCode s
  have keeps (r : Reg) (held : r ∈ ([2#5, 3#5, 4#5, 9#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5] : List Reg)) :
      out.reg r = s.reg r := tag_compare_kept s r held
  have heldWork : WorkRegisters call s := by
    refine ⟨initial.work.arguments.kept ?_, ?_⟩
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> exact loaded.keeps _ (by decide) (by decide) (by decide) (by decide)
    · rw [loaded.keeps _ (by decide) (by decide) (by decide) (by decide)]
      exact initial.work.count
  have payload : s.reg 23#5 = (ciphertextPayload call).base :=
    (loaded.keeps _ (by decide) (by decide) (by decide) (by decide)).trans initial.payload
  have difference : matched call ↔ tagDifferenceValue s = 0#64 := by
    exact tagMatches_iff_native_words _ _ _ _ hasTag _ _ _ _ expected (supplied_value call history hasTag payload heldWork)
  obtain ⟨next, status, mem, _, _⟩ := tag_gate_effect s
  have shape : out = tagBranch.step (runDecoded tagDifference s) := by
    unfold out tagCompareCode
    rw [run_append, single]
  have memory : out.mem = s.mem := by rw [shape]; exact mem
  refine ⟨wrapper_segment call history tag_compare_code pc
    (tag_compare_grants s (tag_reads call history hasTag payload heldWork)), ⟨?_, ?_, ?_, ?_,
      (keeps _ (by decide)).trans payload, ?_⟩⟩
  · change out.pc = _
    rw [shape, next, pc]
    by_cases accepted : matched call
    · rw [if_pos accepted, if_pos (difference.mp accepted), wrapper_pc_plus]
    · rw [if_neg accepted, if_neg (fun eq => accepted (difference.mpr eq)), wrapper_pc_plus]
  · change out.reg 10#5 = _
    rw [shape]; exact status
  · exact (keeps _ (by decide)).trans ((loaded.keeps _ (by decide) (by decide) (by decide) (by decide)).trans initial.stack)
  · refine ⟨heldWork.arguments.kept ?_, ?_⟩
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> exact keeps _ (by decide)
    · rw [keeps _ (by decide)]
      exact heldWork.count
  · exact initial.material.kept (fun p _ => congrArg (·.cells p) (memory.trans loaded.memory))

end Crypto.AES128GCMAD.RISCV64
