import Proofs.AES128GCMAD.X86ExpectedTag
import Proofs.AES128GCMAD.ARMTagReference

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord load_word_effect immediate_effect)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (DataGrants observations ctrAccesses data_read_of_region)
open Crypto.AES128GCMAE.X86_64 (addRegisters add_registers_effect blockAt limbs_block_value)
open Crypto.AES128GCMAD.ARM64 (suppliedAddress supplied_tag_block)
open Crypto.Reference (gcmBlockValue gcmTagMatches gcmTag gcmEncryptedPayload aes128Expand)
open AES128GHASH.X86_64 (limbsAt reverseWord)

theorem ciphertext_at {base : Val} (call : Invocation base) {s : Cpu} {prior : List Crypto.X86_64.Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (work : WorkRegisters call s) :
    ciphertextAddress s = call.cpu.regs.get .rdx + BitVec.ofNat 64 call.sealed.offset := by
  rw [ciphertextAddress, work.arguments.sealed, byteView_read64, (input_encoding_kept call start).offset]

theorem tag_at {base : Val} (call : Invocation base) {s : Cpu} {prior : List Crypto.X86_64.Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (work : WorkRegisters call s) :
    ciphertextAddress s + s.regs.get .r15 = suppliedAddress (call.cpu.regs.get .rdx) call.sealed := by
  have count : s.regs.get .r15 = BitVec.ofNat 64 (call.sealed.bytes.size - 16) := by
    rw [← work.count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ciphertext_at call start work, count, suppliedAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem tag_matches {base : Val} (call : Invocation base) {s : Cpu} {prior : List Crypto.X86_64.Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (state : HashState call s (authenticationValue call)) (hasTag : 16 ≤ call.sealed.bytes.size)
    (expected : @Eq (BitVec 128) (Arm64.rev64 (s.regs.get .rax) ++ Arm64.rev64 (s.regs.get .rdx))
      (gcmBlockValue (gcmTag (aes128Expand call.key) call.iv call.associated.bytes (gcmEncryptedPayload call.sealed.bytes)))) :
    gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes ↔
      tagDifferenceValue s = 0#64 := by
  let p := ciphertextAddress s + s.regs.get .r15
  have value : blockAt s.mem p = suppliedTag call.sealed.bytes hasTag := by
    change Crypto.AES128GCMAE.ARM64.blockAt (byteView s.mem) p = _
    rw [show p = _ from tag_at call start state.work]
    exact supplied_tag_block (input_encoding_kept call start) hasTag
  have actual : @Eq (BitVec 128) (Arm64.rev64 (s.mem.readSize .q p) ++ Arm64.rev64 (s.mem.readSize .q (p + 8#64)))
      (gcmBlockValue (suppliedTag call.sealed.bytes hasTag)) := by
    rw [← value, ← limbs_block_value]
    simp only [limbsAt, AES128GHASH.Limbs.pack, reverseWord]
  exact tagMatches_iff_native_words _ _ _ _ hasTag _ _ _ _ expected actual

private theorem header_read (s : Cpu) :
    ctrAccesses s (loadWord .rcx .r12 8#64 5) = some [⟨false, s.regs.get .r12 + 8#64, 8⟩] := by
  change some [(⟨false, (fromReg .r12 8#64).addr s (s.rip + 5#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem tag_word (s : Cpu) (r : GPR) (off : Val) (len : Nat) :
    ctrAccesses s (xorTagWord r off len) = some [⟨false, (s.regs.get .rcx + s.regs.get .r15) + off, 8⟩] := by
  change some [(⟨false, Ea.addr {base := some .rcx, index := some .r15, disp := off} s (s.rip + BitVec.ofNat 64 len), 8⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, Scale.toVal]

def tagCheckAccesses (sealed tag : Val) : List (List DataAccess) :=
  [[⟨false, sealed + 8#64, 8⟩], [], [⟨false, tag, 8⟩], [⟨false, tag + 8#64, 8⟩], [], [], []]

attribute [local irreducible] Mem.readSize

set_option maxRecDepth 10500 in
theorem tag_check_trace (s : Cpu) (live : s.ms = none) :
    observations (tagDifference ++ [tagBranch]) s =
      staticEvents s.rip (tagDifference ++ [tagBranch])
        (tagCheckAccesses (s.regs.get .r12) (ciphertextAddress s + s.regs.get .r15)) := by
  have add_empty (u : Cpu) : ctrAccesses u (addRegisters .rcx .r12) = some [] := rfl
  have combine_empty (u : Cpu) : ctrAccesses u combineTagWords = some [] := rfl
  have status_empty (u : Cpu) : ctrAccesses u (Crypto.Poly1305.X86_64.immediate .rax 3#64) = some [] := rfl
  have branch_empty (u : Cpu) : ctrAccesses u tagBranch = some [] := rfl
  simp (config := {decide := true}) only [tagDifference, List.cons_append, List.nil_append, tagCheckAccesses, observations,
    header_read, tag_word, ciphertextAddress, load_word_effect, add_registers_effect, xor_tag_word_effect,
    combine_tag_words_effect, immediate_effect, live, Regs.get_set_same, Regs.get_set_ne, BitVec.add_comm, BitVec.zero_add,
    add_empty, combine_empty, status_empty, branch_empty,
    Option.getD_some, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  rfl

private theorem tag_word_read {base : Val} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (off : Nat) (inside : off + 8 ≤ 16) :
    DataPermitted call.authority ⟨false, suppliedAddress (call.cpu.regs.get .rdx) call.sealed + BitVec.ofNat 64 off, 8⟩ := by
  obtain ⟨_, _, offset, room⟩ := call.inputLayout
  have fit : (call.sealed.offset + (call.sealed.bytes.size - 16) + off) + 8 ≤ call.inputExtent := by
    have := call.inputSize
    omega
  rw [suppliedAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact data_read_of_region _ _ call.inputAccess.valid call.inputAccess.read _ 8 fit

set_option maxRecDepth 10500 in
theorem tag_check_grants {base : Val} (call : Invocation base) {s : Cpu} {prior : List Crypto.X86_64.Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (state : HashState call s (authenticationValue call)) (hasTag : 16 ≤ call.sealed.bytes.size) :
    DataGrants call.authority (tagDifference ++ [tagBranch]) s := by
  have position := tag_at call start state.work
  change DataGrants call.authority
    [loadWord .rcx .r12 8#64 5, addRegisters .rcx .r12, xorTagWord .rax 0#64 4,
      xorTagWord .rdx 8#64 5, combineTagWords, Crypto.Poly1305.X86_64.immediate .rax 3#64, tagBranch] s
  refine ⟨⟨_, header_read _, ?_⟩, ⟨[], rfl, by simp⟩, ⟨_, tag_word .., ?_⟩, ⟨_, tag_word .., ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [state.work.arguments.sealed]
    have fit : 16 ≤ call.inputExtent := by have := input_header call; omega
    exact only_access (data_read_of_region _ _ call.inputAccess.valid call.inputAccess.read 8 8 fit)
  · simp (config := {decide := true}) only [load_word_effect, add_registers_effect, state.live,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_zero]
    rw [BitVec.add_comm (s.mem.readSize .q (s.regs.get .r12 + 8#64)), ← ciphertextAddress, position]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using only_access (tag_word_read call hasTag 0 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, add_registers_effect, xor_tag_word_effect, state.live,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_zero]
    rw [BitVec.add_comm (s.mem.readSize .q (s.regs.get .r12 + 8#64)), ← ciphertextAddress, position]
    exact only_access (tag_word_read call hasTag 8 (by decide))

end Crypto.AES128GCMAD.X86_64
