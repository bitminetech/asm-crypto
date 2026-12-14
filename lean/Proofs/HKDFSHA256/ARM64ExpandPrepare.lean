import Proofs.HKDFSHA256.ARM64ExpandMessage
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress read64_eq_of_cells writeWords writeWords_word rangeEvents runRange)
open EthLib.Cryptography.Hash

open Crypto.HMACSHA256.ARM64 (GrantsPreserved localBodies)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The public register file carried through a single HKDF iteration. -/
def LoopRegisters (before out : Arm64.State) : Prop :=
  ∀ i : Fin 10, out.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
    before.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val)))

theorem LoopRegisters.trans {a b c : Arm64.State} (ab : LoopRegisters a b) (bc : LoopRegisters b c) :
    LoopRegisters a c := fun i => (bc i).trans (ab i)

theorem LoopRegisters.of_gpr {a b : Arm64.State}
    (preserved : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → b.readReg64 (.gpr r) = a.readReg64 (.gpr r)) :
    LoopRegisters a b := by
  intro i
  have range := i.isLt
  have value : (BitVec.ofNat 5 (19 + i.val)).toNat = 19 + i.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact preserved _ (by rw [value]; omega) (by rw [value]; omega)

theorem LoopRegisters.write_volatile (s : Arm64.State) (r : BitVec 5) (v : Addr) (volatile : r.toNat < 19) :
    LoopRegisters s (s.writeReg64 (.gpr r) v) := by
  apply LoopRegisters.of_gpr
  intro i lo hi
  have no (k : BitVec 5) (bound : k.toNat < 19 ∨ 28 < k.toNat) : i ≠ k := by
    intro eq
    rw [eq] at lo hi
    rcases bound with l | h <;> omega
  simp [reg_write_gpr, no r (.inl volatile), no 31#5 (.inr (by decide))]

private theorem word_written (m : Arm64.Memory) (p v : Addr) :
    (m.write64 p v).read64 p = v := by
  simpa [writeWords] using (writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide))

private theorem byte_written (m : Arm64.Memory) (p : Addr) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Arm64.Memory.read8, Arm64.Memory.write8]

structure HeaderObservations (head out : Arm64.State) (iteration : Nat)
    (events : List InstructionObservation) : Prop where
  effect : out = innerHeader (counterWritten (loopGuard head)) (decide (iteration = 0))
  tagWrite : (loopGuard head).mem.canWrite (counterByteAddress (loopGuard head)) 1 = true
  headerRun : runRange expand (if iteration = 0 then 0x100 else 0x118) 4 (counterWritten (loopGuard head)) = some out
  shape : events = (rangeEvents expand 0xe8 2 head ++ rangeEvents expand 0xf0 4 (loopGuard head)) ++
    rangeEvents expand (if iteration = 0 then 0x100 else 0x118) 4 (counterWritten (loopGuard head))

theorem ExpandLocalMemory.prepare_header {base s b prk info length head code iteration}
    (c : ExpandLocalMemory base s b prk info length code) (room : ExpandRoom b info length)
    (grants : GrantsPreserved s.mem head.mem)
    (loaded : (expandProgram base).CodeLoaded head.mem) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProfileExpandLocal base head obs out ∧ obs.length = 10 ∧
      out.pc = routineAddress base expand + (if iteration = 0 then 0x110#64 else 0x128#64) ∧
      out.sp = localStack s ∧ out.status = .Running ∧ LoopRegisters head out ∧
      out.mem.read64 (b.scratch.base + 16#64) = BitVec.ofNat 64 (if iteration = 0 then 56 else 24) ∧
      out.mem.read64 (b.scratch.base + 24#64) = BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1)) ∧
      out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) =
        (UInt8.ofNat (iteration + 1)).toBitVec ∧
      MemoryFrame (fun p => (regionSlice b.scratch 16 16).Contains p ∨
        (regionSlice b.scratch (128 + info.bytes.size) 1).Contains p) head.mem out.mem ∧
      HeaderObservations head out iteration obs := by
  let opened := loopGuard head
  let tagged := counterWritten opened
  let first := decide (iteration = 0)
  let out := innerHeader tagged first
  let counterRegion := regionSlice b.scratch (128 + info.bytes.size) 1
  let headers := regionSlice b.scratch 16 16
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have capValid : counterRegion.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have headersValid : headers.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have openedPC : opened.pc = routineAddress base expand + 0xf0#64 := by
    have branch := inv.guard_path room more.le
    simpa only [if_pos more] using branch
  have branch := profile_expand_range inv.pc (by decide) loaded
    (by decide +kernel) (expand_loop_guard head) inv.live
  have throughBranch := grants.trans branch.1.entry_grants
  have counterAddress : counterByteAddress opened = counterRegion.base := by
    change head.readReg64 .x21 + 128#64 + head.readReg64 .x25 = b.scratch.base + BitVec.ofNat 64 (128 + info.bytes.size)
    rw [inv.parameters.scratch, inv.infoLength, BitVec.ofNat_add, BitVec.add_assoc]
  have writeTag : opened.mem.canWrite (counterByteAddress opened) 1 = true := by
    rw [counterAddress, throughBranch.write]
    exact caller_region_write _ b.scratch c.valid.scratch c.scratchWrite (128 + info.bytes.size) 1 (by omega)
  have tag := profile_expand_range openedPC (by decide) (branch.1.keeps_code loaded)
    (by decide +kernel) (expand_write_counter opened writeTag) inv.live
  have beforeHeader := branch.1.append tag.1
  have counterLt : iteration + 1 < 256 :=
    hkdfCounter_bound length iteration room.lengthBound ((hkdfMoreBlocks length iteration).mpr more)
  have countCondition : opened.readReg64 .x24 = 1#64 ↔ iteration = 0 := by
    change head.readReg64 .x24 = 1#64 ↔ _
    rw [inv.counter]
    constructor
    · intro eq
      have v := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at v
      change iteration + 1 = 1 at v
      omega
    · rintro rfl
      rfl
  have tagPC : tagged.pc = routineAddress base expand + BitVec.ofNat 64 (if first then 0x100 else 0x118) := by
    change opened.pc + (if opened.readReg64 .x24 = 1#64 then 16#64 else 40#64) = _
    simp only [openedPC, countCondition, first, decide_eq_true_eq, BitVec.add_assoc]
    split <;> rfl
  have regTag : LoopRegisters head tagged := by
    change LoopRegisters opened tagged
    exact LoopRegisters.write_volatile (opened.setMem _) 9#5 _ (by decide)
  have scratchTag : tagged.readReg64 .x21 = b.scratch.base := (regTag ⟨2, by decide⟩).trans inv.parameters.scratch
  have countTag : tagged.readReg64 .x25 = BitVec.ofNat 64 info.bytes.size :=
    (regTag ⟨6, by decide⟩).trans inv.infoLength
  have headerWrite (off : Nat) (inside : off + 8 ≤ 32) :
      tagged.mem.canWrite (tagged.readReg64 .x21 + BitVec.ofNat 64 off) 8 = true := by
    rw [scratchTag, (grants.trans beforeHeader.entry_grants).write]
    exact caller_region_write _ b.scratch c.valid.scratch c.scratchWrite off 8 (by omega)
  have build := profile_expand_range tagPC (by cases first <;> decide) (beforeHeader.keeps_code loaded)
    (by cases first <;> decide +kernel)
    (expand_inner_header tagged first (headerWrite 16 (by decide)) (headerWrite 24 (by decide))) inv.live
  have outputPC : out.pc = routineAddress base expand + (if iteration = 0 then 0x110#64 else 0x128#64) := by
    change tagged.pc + 16#64 = _
    rw [tagPC, BitVec.add_assoc]
    by_cases zero : iteration = 0 <;> simp [first, zero] <;> rfl
  let counter := (UInt8.ofNat (iteration + 1)).toBitVec
  let offset := BitVec.ofNat 64 (if iteration = 0 then 56 else 24)
  let count := BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1))
  let taggedMem := head.mem.write8 counterRegion.base counter
  let offsetMem := taggedMem.write64 headers.base offset
  let final := offsetMem.write64 (headers.base + 8#64) count
  have tagMemory : tagged.mem = taggedMem := by
    change head.mem.write8 (counterByteAddress opened) ((head.readReg64 .x24).truncate 8) = _
    rw [counterAddress, inv.counter]
    exact congrArg (head.mem.write8 counterRegion.base)
      ((BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64) (iteration + 1)).trans (UInt8.toBitVec_ofNat' _).symm)
  have headerCount : tagged.readReg64 .x25 + (if first then 65#64 else 97#64) = count := by
    rw [countTag]
    unfold count
    by_cases zero : iteration = 0
    · simp only [first, zero, decide_true, if_true]
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    · simp only [first, zero, decide_false, Bool.false_eq_true, if_false]
      rw [← BitVec.ofNat_add]
      congr 1
      omega
  have mem : out.mem = final := by
    change ((tagged.mem.write64 (tagged.readReg64 .x21 + 16#64) (if first then 56#64 else 24#64)).write64
      (tagged.readReg64 .x21 + 24#64) (tagged.readReg64 .x25 + (if first then 65#64 else 97#64))) = final
    rw [scratchTag, headerCount, tagMemory]
    simp only [final, offsetMem, headers, regionSlice, BitVec.add_assoc]
    by_cases zero : iteration = 0 <;> simp [offset, first, zero]
  have counterFrame : MemoryFrame counterRegion.Contains head.mem taggedMem := by
    simpa only [BitVec.add_zero] using byte_write_frame head.mem counterRegion 0 counter capValid
      (by change 0 < 1; decide)
  have offFrame : MemoryFrame headers.Contains taggedMem offsetMem := by
    simpa only [BitVec.add_zero] using word_write_frame taggedMem headers 0 offset headersValid
      (by change 8 ≤ 16; decide)
  have sizeFrame : MemoryFrame (regionSlice headers 8 8).Contains offsetMem final := by
    simpa only [BitVec.add_zero] using word_write_frame offsetMem (regionSlice headers 8 8) 0 count
      (regionSlice_valid _ _ _ headersValid (by change 16 ≤ 16; decide)) (by change 8 ≤ 8; decide)
  have regionMemory : MemoryFrame headers.Contains taggedMem final := by
    apply (offFrame.append sizeFrame).widen
    intro p h
    exact h.elim id (regionSlice_inside _ _ _ headersValid (by change 16 ≤ 16; decide) p)
  have frame : MemoryFrame (fun p => headers.Contains p ∨ counterRegion.Contains p) head.mem final :=
    (counterFrame.append regionMemory).widen (fun _ => Or.symm)
  have regHeader : LoopRegisters tagged out := by
    intro i
    exact LoopRegisters.write_volatile _ 9#5 _ (by decide) i
  refine ⟨out, _, (branch.1.append tag.1).append build.1, ?_, outputPC, inv.sp, inv.live,
    regTag.trans regHeader, ?_, ?_, ?_, ?_, ⟨rfl, writeTag, ?_, ?_⟩⟩
  · rw [List.length_append, List.length_append, branch.2, tag.2, build.2]
  · rw [mem]
    have intact : final.read64 headers.base = offsetMem.read64 headers.base := by
      have r := sizeFrame.read_word (regionSlice headers 0 8)
        (regionSlice_valid _ _ _ headersValid (by change 8 ≤ 16; decide))
        (fun p on off => regionSlices_disjoint _ _ _ _ _ headersValid (by decide : 0 + 8 ≤ 8)
          (by change 16 ≤ 16; decide) p ⟨on, off⟩) 0 (by change 8 ≤ 8; decide)
      simpa only [regionSlice, BitVec.add_zero] using r
    exact intact.trans (word_written taggedMem headers.base offset)
  · have dest : headers.base + 8#64 = b.scratch.base + 24#64 := by
      change b.scratch.base + 16#64 + 8#64 = _
      rw [BitVec.add_assoc]
      rfl
    rw [mem, ← dest]
    exact word_written offsetMem (headers.base + 8#64) count
  · rw [mem]
    have outside : ¬ headers.Contains counterRegion.base := by
      apply fun h => regionSlices_disjoint b.scratch 16 16 (128 + info.bytes.size) 1 c.valid.scratch
        (by omega) (by omega) _ ⟨h, ?_⟩
      simpa only [BitVec.add_zero] using caller_region_contains_offset _ capValid 0 (by change 0 < 1; decide)
    have intact := regionMemory.read8 outside
    rw [← show counterRegion.base = b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size from by
      simp only [counterRegion, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]]
    exact intact.trans (byte_written head.mem counterRegion.base counter)
  · rw [mem]
    exact frame
  · simpa only [first, decide_eq_true_eq] using
      expand_inner_header tagged first (headerWrite 16 (by decide)) (headerWrite 24 (by decide))
  · simp only [first, decide_eq_true_eq, opened, tagged]

theorem ExpandCall.prepare_header {base s b prk info length head events iteration}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base s events head) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base head obs out ∧ obs.length = 10 ∧
      out.pc = routineAddress base expand + (if iteration = 0 then 0x110#64 else 0x128#64) ∧
      out.sp = localStack s ∧ out.status = .Running ∧ LoopRegisters head out ∧
      out.mem.read64 (b.scratch.base + 16#64) = BitVec.ofNat 64 (if iteration = 0 then 56 else 24) ∧
      out.mem.read64 (b.scratch.base + 24#64) = BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1)) ∧
      out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) =
        (UInt8.ofNat (iteration + 1)).toBitVec ∧
      MemoryFrame (fun p => (regionSlice b.scratch 16 16).Contains p ∨
        (regionSlice b.scratch (128 + info.bytes.size) 1).Contains p) head.mem out.mem ∧
      HeaderObservations head out iteration obs := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.prepare_header room prior.grants (prior.keeps_code _ c.executable) inv more
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
