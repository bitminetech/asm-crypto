import Proofs.AES128GCMAE.X86LengthCode

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.Poly1305.X86_64 (DataPermitted loadWord load_word_effect saveWord save_word_effect move move_effect leaWord lea_word_effect)
open Crypto.X86_64 (Event byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (DataGrants observations ctrAccesses data_read_of_region)
open AES128GHASH.X86_64 (inputRegion count)
open Crypto.Reference (gcmLengths)

def lengthAccesses (stack aad : Val) : List (List DataAccess) :=
  [[⟨false, aad + 16#64, 8⟩], [], [], [⟨true, stack + 784#64, 8⟩], [], [], [],
    [⟨true, stack + 792#64, 8⟩], [], [], [], [], []]

private theorem read_aad_count (s : Cpu) :
    ctrAccesses s (loadWord .rax .r13 16#64 4) = some [⟨false, s.regs.get .r13 + 16#64, 8⟩] := by
  change some [(⟨false, (fromReg .r13 16#64).addr s (s.rip + 4#64), 8⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

private theorem store_length (s : Cpu) (offset : Val) :
    ctrAccesses s (saveWord .rsp offset .rax 8) = some [⟨true, s.regs.get .rsp + offset, 8⟩] := by
  change some [(⟨true, (fromReg .rsp offset).addr s (s.rip + 8#64), 8⟩ : DataAccess)] = _
  simp [Ea.addr, Ea.offset, fromReg, BitVec.add_comm]

attribute [local irreducible] Mem.writeSize Mem.readSize

set_option maxRecDepth 10000 in
theorem length_trace (s : Cpu) (live : s.ms = none) :
    observations lengthArgs s = staticEvents s.rip lengthArgs (lengthAccesses (s.regs.get .rsp) (s.regs.get .r13)) := by
  have shift (u : Cpu) : ctrAccesses u bitLength = some [] := rfl
  have reverse (u : Cpu) : ctrAccesses u lengthReverse = some [] := rfl
  have constant (u : Cpu) : ctrAccesses u lengthCount = some [] := rfl
  have copy (u : Cpu) (a b : GPR) : ctrAccesses u (move a b) = some [] := rfl
  have address (u : Cpu) (a b : GPR) (off : Val) (len : Nat) :
      ctrAccesses u (leaWord a b off len) = some [] := rfl
  rw [x86_length_code]
  simp (config := {decide := true}) only [lengthsCode, lengthAccesses, observations, read_aad_count, store_length,
    shift, reverse, constant, copy, address, load_word_effect, shift_shape, reverse_length, save_word_effect, move_effect,
    lea_word_effect, set_count, live, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd, Option.getD_some,
    staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  rfl

set_option maxRecDepth 10000 in
theorem length_grants {base : Val} (call : Invocation base) {s : Cpu} (live : s.ms = none)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (src : s.regs.get .r13 = call.cpu.regs.get .rcx) :
    DataGrants call.authority lengthArgs s := by
  rw [x86_length_code]
  simp only [lengthsCode, DataGrants]
  refine ⟨⟨_, read_aad_count _, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
    ⟨_, store_length _ _, ?_⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨_, store_length _ _, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [src]
    exact only_access (data_read_of_region _ _ call.aadAccess.valid call.aadAccess.read 16 8 (aad_header call))
  · simp (config := {decide := true}) only [load_word_effect, shift_shape, reverse_length, live, Regs.get_set_ne, stack,
      workspace_address, BitVec.add_assoc, BitVec.reduceAdd]
    exact only_access (stack_write call 1448 8 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, shift_shape, reverse_length, save_word_effect, move_effect,
      live, Regs.get_set_ne, stack, workspace_address, BitVec.add_assoc, BitVec.reduceAdd]
    exact only_access (stack_write call 1456 8 (by decide))

def lengthRegion (s : Cpu) : Region := regionSlice (callStack s) 1448 16

set_option maxRecDepth 11000 in
theorem place_length_hash {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s)
    (pc : s.rip = wrapperPC base 0x175) (live : s.ms = none)
    (stack : s.regs.get .rsp = wrapperStack call.cpu) (work : WorkRegisters call.cpu s) :
    let out := execute lengthArgs s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x175) lengthArgs (lengthAccesses (wrapperStack call.cpu) (call.cpu.regs.get .rcx))) out ∧
      HashArguments call out ∧ out.rip = wrapperPC base HashSite.lengths.call.offset ∧
      inputRegion out = lengthRegion call.cpu ∧ blockAt out.mem (wrapperStack call.cpu + 784#64) =
        gcmLengths call.associated.bytes.size call.plaintext.bytes.size := by
  let out := execute lengthArgs s
  have placed := length_arguments s live
  have region : inputRegion out = lengthRegion call.cpu := by
    rw [inputRegion, count, show out.regs.get .rdx = _ from placed.source, show out.regs.get .rcx = _ from placed.count,
      stack, workspace_address, BitVec.add_assoc]
    rfl
  have atSite : out.rip = wrapperPC base HashSite.lengths.call.offset := by
    rw [show out.rip = _ from placed.pc, pc, wrapper_pc_plus]
    rfl
  have go := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.1 pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (length_grants call live stack work.associated) placed.live
  rw [length_trace s live, pc, stack, work.associated] at go
  have area := stack_slot call 1448 16 (by decide)
  have clear (off len : Nat) (fits : off + len ≤ 1448) : (regionSlice (callStack call.cpu) off len).Disjoint (inputRegion out) := by
    rw [region, lengthRegion]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid fits (by change 1448 + 16 ≤ 1536; decide)
  have source := aad_encoding_kept call start
  have count : s.mem.readSize .q (s.regs.get .r13 + 16#64) = BitVec.ofNat 64 call.associated.bytes.size := by
    rw [work.associated, byteView_read64]
    exact source.count
  have message : (s.regs.get .r15).toNat = call.plaintext.bytes.size := by rw [work.count, input_count call]
  have countText : s.regs.get .r15 = BitVec.ofNat 64 call.plaintext.bytes.size := by
    rw [← message, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have bytes := length_block s _ _ count countText
  rw [stack] at bytes
  have kept r a b c d e := placed.kept r a b c d e
  have args : WorkRegisters call.cpu out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exacts [work.key, work.iv, work.plaintext, work.associated, work.output, work.count]
  refine ⟨go, ⟨placed.live, (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans stack,
    placed.state.trans (congrArg (· + 768#64) stack), placed.key.trans (congrArg (· + 704#64) stack),
    ?_, clear 584 72 (by decide), clear 1432 16 (by decide), args⟩, atSite, region, ?_⟩
  · rw [region]
    exact ⟨area.1, fun p hit => call.stackAccess.read p (area.2 p hit)⟩
  · rw [show out.mem = _ from placed.memory]
    exact bytes

end Crypto.AES128GCMAE.X86_64
