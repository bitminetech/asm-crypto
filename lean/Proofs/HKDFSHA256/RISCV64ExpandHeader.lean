import Proofs.HKDFSHA256.RISCV64ExpandBlockCode
import Proofs.HKDFSHA256.RISCV64ExpandSeed
import Proofs.HKDFSHA256.HeaderMemory

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.HMACSHA256.RISCV64 (routineAddress ProgramExecution runOpsEvents write_of_grant)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem LoopInvariant.guard_path {base b s head prk info length iteration}
    (inv : LoopInvariant base b s head prk info length iteration) (room : ExpandRoom b info length)
    (within : iteration ≤ hkdfBlockCount length) :
    (loopState head).pc = routineAddress base expand +
      (if iteration < hkdfBlockCount length then 0xd6#64 else 0x1ca#64) := by
  have bound := room.lengthBound
  change length ≤ 8160 at bound
  have countBound := hkdfBlockCount_bound length room.lengthBound
  change head.pc + BitVec.ofNat 64 (if (head.reg 21).toNat ≤ (head.reg 24).toNat then 248 else 4) = _
  have lengthValue : head.reg 21 = BitVec.ofNat 64 length := inv.lengthValue
  have produced : head.reg 24 = BitVec.ofNat 64 (32 * iteration) := inv.produced
  rw [inv.pc, lengthValue, produced, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 32 * iteration < 2 ^ 64)]
  by_cases more : iteration < hkdfBlockCount length
  · rw [if_pos more, if_neg (Nat.not_le.mpr ((hkdfMoreBlocks length iteration).mpr more)), BitVec.add_assoc]
    rfl
  · have done : length ≤ 32 * iteration := Nat.le_of_not_gt (fun h => more ((hkdfMoreBlocks length iteration).mp h))
    rw [if_neg more, if_pos done, BitVec.add_assoc]
    rfl

def HeadersFrame (b : ExpandBuffers) (info : ByteList) (p : Addr) : Prop :=
  (regionSlice b.scratch (128 + info.bytes.size) 1).Contains p ∨ (regionSlice b.scratch 16 16).Contains p

structure HeaderState (base : Addr) (b : ExpandBuffers) (head out : CPU) (info : ByteList)
    (iteration : Nat) (events : List (List Access)) : Prop where
  pc : out.pc = routineAddress base expand + if iteration = 0 then 0x126#64 else 0x10a#64
  kept : ∀ r : Reg, r ≠ 5 → r ≠ 6 → r ≠ 29 → out.reg r = head.reg r
  padDest : iteration = 0 → out.reg 29#5 = b.scratch.base + 64#64
  offset : out.mem.read64 (b.scratch.base + 16#64) = BitVec.ofNat 64 (if iteration = 0 then 56 else 24)
  count : out.mem.read64 (b.scratch.base + 24#64) = BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1))
  tag : out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) =
    (UInt8.ofNat (iteration + 1)).toBitVec
  frame : MemoryFrame (HeadersFrame b info) head.mem out.mem
  effect : out = headerState (tagState (loopState head)) (decide (iteration = 0))
  shape : events = (runOpsEvents loopCode head ++ runOpsEvents tagCode (loopState head)) ++
    runOpsEvents (if iteration = 0 then firstHeaderCode else laterHeaderCode) (tagState (loopState head))

theorem ExpandCall.prepare_header {base s b prk info length head events iteration}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events head) (inv : LoopInvariant base b s head prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProgramExecution base head obs out ∧ obs.length ≤ 12 ∧ HeaderState base b head out info iteration obs := by
  let opened := loopState head
  let tagged := tagState opened
  let first := decide (iteration = 0)
  let out := headerState tagged first
  let tagCell := regionSlice b.scratch (128 + info.bytes.size) 1
  let headers := regionSlice b.scratch 16 16
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have tagValid : tagCell.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have headersValid : headers.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have openedPC : opened.pc = routineAddress base expand + 0xd6#64 := by
    simpa only [if_pos more] using inv.guard_path room more.le
  have branch := loop_fetched base head inv.pc (c.code.preserved prior)
  have throughBranch := prior.append branch
  have tagAddr : tagAddress opened = tagCell.base := by
    change head.reg 19#5 + 128#64 + head.reg 23#5 = b.scratch.base + BitVec.ofNat 64 (128 + info.bytes.size)
    rw [inv.scratch, inv.infoLength, BitVec.ofNat_add, BitVec.add_assoc]
  have writeTag : (Access.write (tagAddress opened) .byte).permitted opened.mem = true := by
    rw [tagAddr]
    exact InRegion.permitted_write
      ⟨128 + info.bytes.size, by change 128 + info.bytes.size + 1 ≤ b.scratch.bytes; omega, Nat.mod_one _, rfl⟩ (Nat.mod_one _)
      (((throughBranch.permissions _ _).1).trans c.scratchWrite)
  have tagRun := tag_fetched base opened openedPC (c.code.preserved throughBranch) writeTag
  have beforeHeader := throughBranch.append tagRun
  have counterLt := hkdfCounter_bound length iteration room.lengthBound ((hkdfMoreBlocks length iteration).mpr more)
  have countCondition : opened.reg 22 = 1#64 ↔ iteration = 0 := by
    change head.reg 22#5 = _ ↔ _
    rw [inv.counter]
    constructor
    · intro eq
      have value := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at value
      change iteration + 1 = 1 at value
      omega
    · rintro rfl
      rfl
  have atHeader : tagged.pc = routineAddress base expand + (if first then 0xe6#64 else 0xfc#64) := by
    change opened.pc + BitVec.ofNat 64 (if opened.reg 22 = 1#64 then 16 else 38) = _
    rw [openedPC, BitVec.add_assoc]
    by_cases zero : iteration = 0
    · rw [if_pos (countCondition.mpr zero)]
      simp only [first, zero, decide_true, if_true]
      rfl
    · rw [if_neg (fun h => zero (countCondition.mp h))]
      simp only [first, decide_eq_false_iff_not.mpr zero, Bool.false_eq_true, if_false]
      rfl
  have taggedReg (r : Reg) (no5 : r ≠ 5) (no6 : r ≠ 6) : tagged.reg r = head.reg r := by
    by_cases eq : r = 0
    · subst r
      rw [reg_zero, reg_zero]
    · simp only [tagged, tagState, opened, loopState, reg_advance, reg_put, reg_write,
        if_neg eq, if_neg no5, if_neg no6]
  have scratchAt : tagged.reg 19 = b.scratch.base := (taggedReg _ (by decide) (by decide)).trans inv.scratch
  have countAt : tagged.reg 23 = BitVec.ofNat 64 info.bytes.size :=
    (taggedReg _ (by decide) (by decide)).trans inv.infoLength
  have writeHeader (off : Nat) (inside : off + 8 ≤ 32) (aligned : off % 8 = 0) :
      (Access.write (tagged.reg 19 + BitVec.ofNat 64 off) .double).permitted tagged.mem = true := by
    rw [scratchAt]
    exact write_of_grant c.scratchAligned (by omega) aligned
      (((beforeHeader.permissions _ _).1).trans c.scratchWrite)
  have through := header_fetched base tagged first atHeader (c.code.preserved beforeHeader)
    (writeHeader 16 (by decide) (by decide)) (writeHeader 24 (by decide) (by decide))
  have endPC : out.pc = routineAddress base expand + if iteration = 0 then 0x126#64 else 0x10a#64 := by
    by_cases zero : iteration = 0
    · have pc : tagged.pc = routineAddress base expand + 0xe6#64 := by
        simpa only [first, zero, decide_true, if_true] using atHeader
      simp only [out, headerState, first, zero, decide_true, if_true, pc_advance, pc_put, pc_write, pc, BitVec.add_assoc]
      rfl
    · have pc : tagged.pc = routineAddress base expand + 0xfc#64 := by
        simpa only [first, zero, decide_false, Bool.false_eq_true, if_false] using atHeader
      simp only [out, headerState, first, zero, decide_false, Bool.false_eq_true, if_false, pc_advance, pc_put, pc_write, pc, BitVec.add_assoc]
      rfl
  let tagWord := (UInt8.ofNat (iteration + 1)).toBitVec
  let offWord := BitVec.ofNat 64 (if iteration = 0 then 56 else 24)
  let countWord := BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1))
  have tagMem : tagged.mem = headerTag b info iteration head.mem := by
    have encoded : (opened.reg 22).truncate 8 = tagWord := by
      change (head.reg 22#5).truncate 8 = _
      rw [inv.counter]
      exact (BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64) (iteration + 1)).trans
        (UInt8.toBitVec_ofNat' _).symm
    change opened.mem.write8 (tagAddress opened) ((opened.reg 22).truncate 8) = headerTag b info iteration head.mem
    rw [tagAddr, encoded]
    rfl
  have finalMem : out.mem = writtenHeaders b info iteration head.mem := by
    have eq : tagged.reg 23 + (if first then 65#64 else 97#64) = countWord := by
      rw [countAt]
      change BitVec.ofNat 64 info.bytes.size + (if first then 65#64 else 97#64) =
        BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1))
      by_cases zero : iteration = 0
      · have n : 64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1) = info.bytes.size + 65 := by
          rw [if_pos zero]
          omega
        rw [n, BitVec.ofNat_add]
        simp only [first, zero, decide_true, if_true]
      · have n : 64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1) = info.bytes.size + 97 := by
          rw [if_neg zero]
          omega
        rw [n, BitVec.ofNat_add]
        simp only [first, decide_eq_false_iff_not.mpr zero, Bool.false_eq_true, if_false]
    have offset : (if first then (56 : Addr) else 24) = offWord := by
      by_cases zero : iteration = 0 <;> simp [first, zero, offWord]
    have actual : out.mem = innerHeaders tagged first := by
      change (headerState tagged first).mem = _
      generalize first = candidate
      cases candidate <;> rfl
    rw [actual]
    simp only [innerHeaders, offset, eq, scratchAt, tagMem, writtenHeaders, offWord, countWord, headerOffset, headerCount]
  have typed := written_headers_cells b info iteration head.mem c.valid.scratch capacity
  have cells : HeaderCells b info iteration head.mem out.mem :=
    finalMem.symm ▸ typed
  refine ⟨out, _, (branch.append tagRun).append through, ?_, ⟨endPC, ?_, ?_, cells.offset, cells.count, cells.tag, cells.frame, rfl, ?_⟩⟩
  · simp only [List.length_append, Crypto.HMACSHA256.RISCV64.runOpsEvents_length]
    cases first <;> decide
  · intro r no5 no6 no29
    have preserved (state : CPU) (choice : Bool) : (headerState state choice).reg r = state.reg r := by
      by_cases zero : r = 0
      · subst r
        rw [reg_zero, reg_zero]
      · cases choice <;>
          simp only [headerState, if_true, if_false, Bool.false_eq_true, reg_advance, reg_put, reg_write,
            if_neg zero, if_neg no5, if_neg no29]
    exact (preserved tagged first).trans (taggedReg r no5 no6)
  · intro zero
    have ready : first = true := by simp [first, zero]
    change (headerState tagged first).reg 29#5 = _
    rw [ready]
    have address : (headerState tagged true).reg 29#5 = tagged.reg 19 + 64#64 := by
      simp (config := {decide := true}) only [headerState, if_true, reg_advance, reg_put, if_false]
    rw [address, scratchAt]
  · change (runOpsEvents loopCode head ++ runOpsEvents tagCode opened) ++
      runOpsEvents (if first then firstHeaderCode else laterHeaderCode) tagged = _
    unfold first opened tagged
    by_cases zero : iteration = 0
    · simp only [zero, decide_true, if_true, opened]
    · simp only [if_neg zero, decide_eq_false_iff_not.mpr zero, Bool.false_eq_true, if_false, opened]

end Crypto.HKDFSHA256.RISCV64
