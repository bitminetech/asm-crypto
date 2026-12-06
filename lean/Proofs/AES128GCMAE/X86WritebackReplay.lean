import Proofs.AES128GCMAE.X86WritebackCode

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect leaWord lea_word_effect
  saveWord save_word_effect storeImmediate store_immediate_effect DataPermitted)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations DataGrants data_write_of_region ctrAccesses)
open Crypto.Reference (gcmRequired)

def writebackAccesses (stack output tag : Val) : List (List DataAccess) :=
  [[⟨false, stack + 768#64, 8⟩], [⟨false, stack + 720#64, 8⟩],
   [⟨false, stack + 776#64, 8⟩], [⟨false, stack + 728#64, 8⟩], [],
   [⟨true, tag, 8⟩], [⟨true, tag + 8#64, 8⟩], [⟨true, output + 8#64, 8⟩], [],
   [⟨true, output + 16#64, 8⟩], []]

private theorem read_word (s : Cpu) (dst : GPR) (offset : Val) :
    ctrAccesses s (loadWord dst .rsp offset 8) = some [⟨false, s.regs.get .rsp + offset, 8⟩] := by
  change some [(⟨false, (fromReg .rsp offset).addr s (s.rip + 8#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem read_mask (s : Cpu) (dst : GPR) (offset : Val) :
    ctrAccesses s (combineTagWord dst offset) = some [⟨false, s.regs.get .rsp + offset, 8⟩] := by
  change some [(⟨false, (fromReg .rsp offset).addr s (s.rip + 8#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem store_word (s : Cpu) (dst src : GPR) (offset : Val) (len : Nat) :
    ctrAccesses s (saveWord dst offset src len) = some [⟨true, s.regs.get dst + offset, 8⟩] := by
  change some [(⟨true, (fromReg dst offset).addr s (s.rip + BitVec.ofNat 64 len), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem store_offset (s : Cpu) :
    ctrAccesses s (storeImmediate .r14 8#64 24#64 8) = some [⟨true, s.regs.get .r14 + 8#64, 8⟩] := by
  change some [(⟨true, (fromReg .r14 8#64).addr s (s.rip + 8#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

attribute [local irreducible] Mem.readSize Mem.writeSize

set_option maxRecDepth 11000 in
theorem writeback_trace (s : Cpu) (live : s.ms = none) :
    observations outputWrites s = staticEvents s.rip outputWrites
      (writebackAccesses (s.regs.get .rsp) (s.regs.get .r14) (tagAddress s)) := by
  have addr (u : Cpu) : ctrAccesses u tagAddressOp = some [] := rfl
  have len (u : Cpu) : ctrAccesses u (leaWord .rax .r15 16#64 4) = some [] := rfl
  have done (u : Cpu) : ctrAccesses u successStatus = some [] := rfl
  rw [writeback_code_bound]
  simp (config := {decide := true}) only [writebackCode, writebackAccesses, observations, read_word, read_mask, store_word,
    store_offset, addr, len, done, load_word_effect, combine_tag_word, tag_address_effect, save_word_effect,
    store_immediate_effect, lea_word_effect, success_status_effect, live, Regs.get_set_same, Regs.get_set_ne,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, tagAddress, Option.getD_some,
    staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  rfl

def tagRegion {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) (24 + call.plaintext.bytes.size) 16

theorem tag_position {base : Val} (call : Invocation base) {s : Cpu} (work : WorkRegisters call.cpu s) :
    tagAddress s = (tagRegion call).base := by
  unfold tagAddress tagRegion
  rw [work.output, work.count]
  have count : wrapperInputCount call.cpu = BitVec.ofNat 64 call.plaintext.bytes.size := by
    rw [← input_count call, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [count]
  simp only [regionSlice, outputBuffer, BitVec.ofNat_add, BitVec.add_assoc]
  rw [BitVec.add_comm (BitVec.ofNat 64 call.plaintext.bytes.size) 24#64]

private theorem local_read {base : Val} (call : Invocation base) (off : Nat) (fits : off + 8 ≤ 824) :
    DataPermitted call.authority ⟨false, wrapperStack call.cpu + BitVec.ofNat 64 off, 8⟩ := by
  rw [workspace_address, BitVec.add_assoc, ← show BitVec.ofNat 64 664 = 664#64 from rfl, ← BitVec.ofNat_add]
  exact stack_read call (664 + off) 8 (by omega)

private theorem writeback_grants {base : Val} (call : Invocation base) {s : Cpu}
    (live : s.ms = none) (stack : s.regs.get .rsp = wrapperStack call.cpu) (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) : DataGrants call.authority outputWrites s := by
  have space := room.trans call.capacity
  unfold gcmRequired at space
  have out (off : Nat) (fit : off + 8 ≤ call.outputExtent) :
      DataPermitted call.authority ⟨true, call.cpu.regs.get .r8 + BitVec.ofNat 64 off, 8⟩ :=
    data_write_of_region _ _ call.outputAccess.valid call.outputAccess.write off 8 fit
  have location := tag_position call work
  rw [writeback_code_bound]
  simp only [writebackCode, DataGrants]
  refine ⟨⟨_, read_word .., ?_⟩, ⟨_, read_mask .., ?_⟩, ⟨_, read_word .., ?_⟩, ⟨_, read_mask .., ?_⟩, ⟨[], rfl, by simp⟩,
    ⟨_, store_word .., ?_⟩, ⟨_, store_word .., ?_⟩, ⟨_, store_offset _, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨_, store_word .., ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [stack]; exact only_access (local_read call 768 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, live, Regs.get_set_ne, stack]
    exact only_access (local_read call 720 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, live, Regs.get_set_ne, stack]
    exact only_access (local_read call 776 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, live, Regs.get_set_ne, stack]
    exact only_access (local_read call 728 (by decide))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, tag_address_effect, live,
      Regs.get_set_ne, Regs.get_set_same, tagAddress, BitVec.add_zero]
    rw [← tagAddress, location]
    exact only_access (out (24 + call.plaintext.bytes.size) (by omega))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, tag_address_effect, save_word_effect, live,
      Regs.get_set_ne, Regs.get_set_same, tagAddress]
    rw [← tagAddress, location]
    change ∀ e ∈ [⟨true, call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size) + 8#64, 8⟩],
      DataPermitted call.authority e
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact only_access (out (24 + call.plaintext.bytes.size + 8) (by omega))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, tag_address_effect, save_word_effect, live,
      Regs.get_set_ne, work.output]
    exact only_access (out 8 (by omega))
  · simp (config := {decide := true}) only [load_word_effect, combine_tag_word, tag_address_effect, save_word_effect,
      store_immediate_effect, lea_word_effect, live, Regs.get_set_ne, work.output]
    exact only_access (out 16 (by omega))

theorem replay_writeback {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (pc : s.rip = wrapperPC base 0x1c1)
    (live : s.ms = none) (stack : s.regs.get .rsp = wrapperStack call.cpu) (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    let out := execute outputWrites s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x1c1) outputWrites
        (writebackAccesses (wrapperStack call.cpu) (call.cpu.regs.get .r8) (tagRegion call).base)) out ∧
      OutputStoreResult s out ∧ out.rip = wrapperPC base 0x202 := by
  have effect := output_store_effect s live
  have actual := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.1 pc
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (writeback_grants call live stack work room) effect.live
  rw [writeback_trace s live, pc, stack, work.output, tag_position call work] at actual
  refine ⟨actual, effect, ?_⟩
  rw [effect.pc, pc, wrapper_pc_plus]

end Crypto.AES128GCMAE.X86_64
