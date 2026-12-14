import Proofs.KzgCellChallenge.RISCVPrefix
import Proofs.KzgCellChallenge.RISCVResources

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Width Access)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op execute dataEvents DataGrants data_grants_of_events)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

set_option maxRecDepth 8192 in
theorem count_arguments_events (s : CPU) : dataEvents arguments s =
    [.read (s.reg 11#5) .double, .read (s.reg 11#5 + 16#64) .double] := by
  simp (config := {decide := true}) [dataEvents, arguments, scalar, liftInstruction, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, CPU.advance, CPU.put,
    CPU.write, CPU.reg, Vector.getElem_set]

set_option maxRecDepth 8192 in
theorem metadata_events (s : CPU) : dataEvents stores s =
    [.write (s.reg 19#5 + 16#64) .double, .write (s.reg 19#5) .double, .write (s.reg 19#5 + 8#64) .double] := by
  simp (config := {decide := true}) [dataEvents, stores, scalar, liftInstruction, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.store, CPU.advance, CPU.put,
    CPU.write, CPU.reg, Vector.getElem_set]

set_option maxRecDepth 8192 in
theorem domain_events (s : CPU) : dataEvents domainCode s = [
    .read (domainPtr s) .double, .write (s.reg 19#5 + 24#64) .double,
    .read (domainPtr s + 8#64) .double, .write (s.reg 19#5 + 32#64) .double,
    .write (s.reg 19#5 + 40#64) .double, .write (s.reg 19#5 + 48#64) .double] := by
  simp (config := {decide := true}) [dataEvents, domainCode, domainPtr, scalar, liftInstruction, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, Width.store, CPU.advance, CPU.put,
    CPU.write, CPU.reg, Vector.getElem_set, BitVec.add_assoc]

theorem argument_rights {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (request : s.reg 11#5 = c.request.base) : DataGrants arguments s := by
  let r := c.request.request
  have listed : r ∈ c.request.shared := by simp [r, RequestLayout.shared]
  have sharedMem : r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := List.mem_append_left _ listed
  have aligned := c.geometry.aligned r (List.mem_append_left _ listed)
  have word (off : Nat) (alignedOffset : off % 8 = 0) (fits : off + 8 ≤ 56) :
      (Access.read (c.request.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned_address r.base off aligned alignedOffset, view.read sharedMem off 8 fits⟩
  apply data_grants_of_events
  rw [count_arguments_events, request]
  intro a hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · simpa only [BitVec.add_zero] using word 0 (by decide) (by decide)
  · exact word 16 (by decide) (by decide)

theorem work_word_right {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (work : s.reg 19#5 = c.cpu.reg 12#5)
    (off : Nat) (alignedOffset : off % 8 = 0) (fits : off + 8 ≤ 72) :
    (Access.write (s.reg 19#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
  let r := c.args.work (c.cpu.reg 12#5)
  have listed : r ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [r, exclusive]
  have aligned := c.geometry.aligned r (List.mem_append_right _ listed)
  have room : off + 8 ≤ r.bytes := by
    change off + 8 ≤ workExtent _ _
    unfold workExtent inputExtent
    omega
  rw [work]
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_address r.base off aligned alignedOffset, view.write listed off 8 room⟩

theorem metadata_rights {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (work : s.reg 19#5 = c.cpu.reg 12#5) : DataGrants stores s := by
  apply data_grants_of_events
  rw [metadata_events]
  intro a hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl
  · exact work_word_right view work 16 (by decide) (by decide)
  · simpa only [BitVec.add_zero] using work_word_right view work 0 (by decide) (by decide)
  · exact work_word_right view work 8 (by decide) (by decide)

theorem domain_rights {image : Image} {base : Addr} {c : Invocation image base} {s : CPU}
    (view : MemoryView c s.mem) (work : s.reg 19#5 = c.cpu.reg 12#5) (pc : s.pc = base + 84#64) :
    DataGrants domainCode s := by
  let r := domainRegion base
  have listed : r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) := by simp [r, shared, codeRegions]
  have aligned : r.base.toNat % 8 = 0 := aligned_address _ 7216 c.baseAligned (by decide)
  have source : domainPtr s = r.base := domain_linked s base pc
  have read (off : Nat) (alignedOffset : off % 8 = 0) (fits : off + 8 ≤ 16) :
      (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
    exact ⟨aligned_address _ _ aligned alignedOffset, view.read listed off 8 fits⟩
  apply data_grants_of_events
  rw [domain_events, source]
  intro a hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [BitVec.add_zero] using read 0 (by decide) (by decide)
  · exact work_word_right view work 24 (by decide) (by decide)
  · exact read 8 (by decide) (by decide)
  · exact work_word_right view work 32 (by decide) (by decide)
  · exact work_word_right view work 40 (by decide) (by decide)
  · exact work_word_right view work 48 (by decide) (by decide)

end Crypto.Kzg.CellChallenge.RISCV64
