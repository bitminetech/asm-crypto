import Proofs.AES128GCMAD.X86DecipherMaterial
import Proofs.AES128GCMAD.X86Finish

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect saveWord save_word_effect DataPermitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (staticEvents rangeAddresses)
open Crypto.X86_64 (Event MemoryEffect read64_write64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapper_pc_plus wrapperStack wrapperOutputCapacity outputBuffer
  successStatus success_status_effect)
open Crypto.AES128CTR.X86_64 (DataGrants observations ctrAccesses data_write_of_region)

private theorem header_code : outputWrites = [storeImmediate .r14 8#64 24#64 8, saveWord .r14 16#64 .r15 4, successStatus] := by
  decide +kernel

def outputHeaderRegion {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 16

def headerMemory (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.get .r14 + 8#64) 24#64).writeSize .q (s.regs.get .r14 + 16#64) (s.regs.get .r15)

def outputWriteAccesses (p : Val) : List (List DataAccess) :=
  [[⟨true, p + 8#64, 8⟩], [⟨true, p + 16#64, 8⟩], []]

private theorem write_frame (s : Cpu) (live : s.ms = none) :
    let out := execute outputWrites s
    out.mem = headerMemory s ∧ out.rip = s.rip + 17#64 ∧ out.ms = none ∧ out.regs.get .rsp = s.regs.get .rsp ∧
      out.regs.get .rax = 0#64 := by
  rw [header_code]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [store_immediate_effect, save_word_effect, success_status_effect, live,
    headerMemory, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc, BitVec.reduceAdd]

private theorem offset_store (s : Cpu) :
    ctrAccesses s (storeImmediate .r14 8#64 24#64 8) = some [⟨true, s.regs.get .r14 + 8#64, 8⟩] := by
  change some [(⟨true, (fromReg .r14 8#64).addr s (s.rip + 8#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem count_store (s : Cpu) :
    ctrAccesses s (saveWord .r14 16#64 .r15 4) = some [⟨true, s.regs.get .r14 + 16#64, 8⟩] := by
  change some [(⟨true, (fromReg .r14 16#64).addr s (s.rip + 4#64), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

private theorem output_trace (s : Cpu) (live : s.ms = none) :
    observations outputWrites s = staticEvents s.rip outputWrites (outputWriteAccesses (s.regs.get .r14)) := by
  have empty (u : Cpu) : ctrAccesses u successStatus = some [] := rfl
  rw [header_code]
  simp only [observations, offset_store, count_store, store_immediate_effect, save_word_effect, live, empty,
    Option.getD_some, outputWriteAccesses, staticEvents, rangeAddresses, List.zip_cons_cons, List.zip_nil_left]
  rfl

private theorem output_grants {base : Val} (call : Invocation base) {s : Cpu} (live : s.ms = none)
    (dst : s.regs.get .r14 = call.cpu.regs.get .r8) (fit : 24 ≤ call.outputExtent) :
    DataGrants call.authority outputWrites s := by
  rw [header_code]
  have write (off : Nat) (bound : off + 8 ≤ call.outputExtent) : DataPermitted call.authority
      ⟨true, call.cpu.regs.get .r8 + BitVec.ofNat 64 off, 8⟩ :=
    data_write_of_region _ _ call.outputAccess.valid call.outputAccess.write off 8 bound
  refine ⟨⟨_, offset_store _, ?_⟩, ⟨_, count_store _, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · rw [dst]
    exact only_access (write 8 (by omega))
  · simp only [store_immediate_effect, live, dst]
    exact only_access (write 16 fit)

structure PlaintextHeader {base : Val} (call : Invocation base) (s out : Cpu) : Prop where
  memory : out.mem = headerMemory s
  pc : out.rip = wrapperPC base exitOffset
  stack : out.regs.get .rsp = wrapperStack call.cpu
  live : out.ms = none
  status : out.regs.get .rax = 0#64

set_option maxRecDepth 10000 in
theorem write_plaintext_header {base : Val} (call : Invocation base) {entry s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (done : DecipherResult call entry s)
    (fit : 24 ≤ call.outputExtent) :
    let out := execute outputWrites s
    LinkedReplay (family base) call.authority s
      (staticEvents (wrapperPC base 0x20a) outputWrites (outputWriteAccesses (call.cpu.regs.get .r8))) out ∧
      PlaintextHeader call s out := by
  obtain ⟨mem, pc, live, stack, status⟩ := write_frame s done.live
  have path := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.2.2.2.1 done.returns
    ((call.images.kept call.imagesAllowed start) .wrapper) (call.imagesAllowed .wrapper)
    (output_grants call done.live done.work.arguments.output fit) live
  rw [output_trace s done.live, done.returns, done.work.arguments.output] at path
  have atExit : (execute outputWrites s).rip = wrapperPC base exitOffset := by
    rw [pc, done.returns, wrapper_pc_plus]
    rfl
  exact ⟨path, ⟨mem, atExit, stack.trans done.rsp, live, status⟩⟩

theorem output_word_keeps {base : Val} (call : Invocation base) (off : Nat) (fit : off + 8 ≤ call.outputExtent)
    (m : Mem) (v : Val) (p : Val) (apart : ¬(regionSlice (outputBuffer call.cpu call.outputExtent) off 8).Contains p) :
    (m.writeSize .q (call.cpu.regs.get .r8 + BitVec.ofNat 64 off) v).read p = m.read p := by
  apply MemoryEffect.frame (MemoryEffect.write .q _ v)
  rintro ⟨i, fits, rfl⟩
  exact apart (caller_region_contains_offset _ (regionSlice_valid _ _ _ call.outputAccess.valid fit) i fits)

theorem header_leaves_payload {base : Val} (call : Invocation base) {s : Cpu} (work : WorkRegisters call s)
    (fit : 24 ≤ call.outputExtent) (p : Val) (apart : ¬(outputHeaderRegion call).Contains p) :
    (headerMemory s).read p = s.mem.read p := by
  have keep (off : Nat) (lo : 8 ≤ off) (hi : off + 8 ≤ 24) (m : Mem) (v : Val) :=
    output_word_keeps call off (by omega) m v p (fun hit =>
      apart (regionSlice_subset _ _ _ _ _ call.outputAccess.valid lo hi (by change 24 ≤ call.outputExtent; exact fit) p hit))
  rw [headerMemory, work.arguments.output, keep 16 (by decide) (by decide), keep 8 (by decide) (by decide)]

theorem plaintext_headers {base : Val} (call : Invocation base) {s : Cpu} (work : WorkRegisters call s)
    (fit : 24 ≤ call.outputExtent) :
    (headerMemory s).readSize .q (call.cpu.regs.get .r8 + 8#64) = 24#64 ∧
      (headerMemory s).readSize .q (call.cpu.regs.get .r8 + 16#64) = BitVec.ofNat 64 (call.sealed.bytes.size - 16) := by
  rw [headerMemory, work.arguments.output]
  constructor
  · have word := read64_write64 s.mem (call.cpu.regs.get .r8 + 8#64) 24#64
    refine Eq.trans ?_ word
    rw [Mem.readSize, Mem.readSize]
    apply Mem.readN_congr _ _ _ 8
    intro i active
    have addr := caller_region_contains_offset _ (regionSlice_valid _ 8 8 call.outputAccess.valid
      (by change 16 ≤ call.outputExtent; omega)) i active
    apply output_word_keeps call 16 fit
    exact fun hit => regionSlices_disjoint _ 8 8 16 8 call.outputAccess.valid (by decide)
      (by change 24 ≤ call.outputExtent; exact fit) _ ⟨addr, hit⟩
  · rw [read64_write64, ← work.count, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Crypto.AES128GCMAD.X86_64
