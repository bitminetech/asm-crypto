import Proofs.HKDFSHA256.ARM64ExpandInfo
import Proofs.HKDFSHA256.MemoryFrame
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress writeWords writeWords_outside writeWords_byte read64_byte stack_mask rangeEvents runRange)

open Crypto.HMACSHA256.ARM64 (GrantsPreserved localBodies)

set_option maxRecDepth 8192
set_option maxHeartbeats 4300000

theorem ExpandLocalMemory.copy_previous {base s b prk info length ready code} (c : ExpandLocalMemory base s b prk info length code)
    (room : ExpandRoom b info length) (grants : GrantsPreserved s.mem ready.mem)
    (loaded : (expandProgram base).CodeLoaded ready.mem)
    (pc : ready.pc = routineAddress base expand + 0x128#64) (sp : ready.sp = localStack s)
    (live : ready.status = .Running) (scratch : ready.readReg64 .x21 = b.scratch.base) :
    ∃ out obs, ProfileExpandLocal base ready obs out ∧ obs.length = 4 ∧
      out.pc = routineAddress base expand + 0x138#64 ∧ out.sp = ready.sp ∧ out.status = ready.status ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 →
        out.readReg64 (.gpr r) = ready.readReg64 (.gpr r)) ∧
      (∀ i : Fin 32, out.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
        ready.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val)) ∧
      MemoryFrame (regionSlice b.scratch 96 32).Contains ready.mem out.mem ∧
      runRange expand 0x128 2 ready = some (graftPreviousPair ready 160#64 96#64) ∧
      runRange expand 0x130 2 (graftPreviousPair ready 160#64 96#64) = some out ∧
      obs = rangeEvents expand 0x128 2 ready ++ rangeEvents expand 0x130 2 (graftPreviousPair ready 160#64 96#64) ∧
      out = graftPreviousPair (graftPreviousPair ready 160#64 96#64) 176#64 112#64 := by
  let mid := graftPreviousPair ready 160#64 96#64
  let out := graftPreviousPair mid 176#64 112#64
  let dest := regionSlice b.scratch 96 32
  have valid : dest.Valid := regionSlice_valid _ _ _ c.valid.scratch (by have h : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch; omega)
  have inside (p : Addr) : dest.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by have h : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch; omega) p
  have aligned : ready.spAligned = true := by
    rw [Arm64.State.spAligned, sp, stack_mask _ c.local_alignment]
    rfl
  have read (off : Nat) (fit : off + 8 ≤ 192) :
      ready.mem.canRead (ready.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [sp]
    exact grants.read _ _ (c.local_read off 8 fit)
  have store (off : Nat) (fit : off + 8 ≤ 128) :
      ready.mem.canWrite (ready.readReg64 .x21 + BitVec.ofNat 64 off) 8 = true := by
    rw [scratch, grants.write]
    exact caller_region_write _ b.scratch c.valid.scratch c.scratchWrite _ _ (by have h : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch; omega)
  have runFirst := expand_first_previous_pair ready aligned (read 160 (by decide)) (read 168 (by decide))
    (store 96 (by decide)) (store 104 (by decide))
  have a := profile_expand_range pc (by decide) loaded (by decide +kernel) runFirst live
  have r (t : Arm64.State) (st sc : Addr) (i : BitVec 5) (no9 : i ≠ 9#5) (no10 : i ≠ 10#5) :
      (graftPreviousPair t st sc).readReg64 (.gpr i) = t.readReg64 (.gpr i) := by
    by_cases zero : i = 31#5
    · subst i
      rfl
    · simp [graftPreviousPair, Arm64.Reg.x9, Arm64.Reg.x10, no9, no10, zero]
  have midSP : mid.sp = ready.sp := rfl
  have dstSame : mid.readReg64 .x21 = ready.readReg64 .x21 := r _ _ _ _ (by decide) (by decide)
  have midPC : mid.pc = routineAddress base expand + 0x130#64 := by
    change ready.pc + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have runBack := expand_second_previous_pair mid aligned
      (by rw [midSP]; exact a.1.entry_grants.read _ _ (read 176 (by decide)))
      (by rw [midSP]; exact a.1.entry_grants.read _ _ (read 184 (by decide)))
      (by rw [dstSame, a.1.entry_grants.write]; exact store 112 (by decide))
      (by rw [dstSame, a.1.entry_grants.write]; exact store 120 (by decide))
  have back := profile_expand_range midPC (by decide) (a.1.keeps_code loaded)
    (by decide +kernel) runBack live
  let words (i : Nat) := ready.mem.read64 (ready.sp + 160#64 + BitVec.ofNat 64 (8 * i))
  have memFirst : mid.mem = writeWords ready.mem dest.base words 2 := by
    simp [mid, graftPreviousPair, dest, regionSlice, writeWords, words, scratch, BitVec.add_assoc]
  have frameFirst : MemoryFrame dest.Contains ready.mem mid.mem := by
    intro p outside
    rw [memFirst]
    exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 16 ≤ 32) (caller_outside_delta _ valid p outside))
  have wordSame (off : Nat) (fit : off + 8 ≤ 192) :
      mid.mem.read64 (ready.sp + BitVec.ofNat 64 off) = ready.mem.read64 (ready.sp + BitVec.ofNat 64 off) := by
    apply frameFirst.read64
    intro i hit
    have point : b.stack.Contains (ready.sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := by
      rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.local_contains _ (by have := i.isLt; omega)
    exact c.valid.stackScratch _ ⟨point, inside _ hit⟩
  have whole : out.mem = writeWords ready.mem dest.base words 4 := by
    have w2 := wordSame 176 (by decide)
    have w3 := wordSame 184 (by decide)
    change ((mid.mem.write64 (mid.readReg64 .x21 + 112#64) (mid.mem.read64 (mid.sp + 176#64))).write64
      (mid.readReg64 .x21 + 112#64 + 8#64) (mid.mem.read64 (mid.sp + 176#64 + 8#64))) = _
    rw [midSP, dstSame, scratch, w2, show ready.sp + 176#64 + 8#64 = ready.sp + 184#64 from by rw [BitVec.add_assoc]; rfl,
      w3, memFirst]
    simp [dest, regionSlice, writeWords, words, BitVec.add_assoc]
  refine ⟨out, _, a.1.append back.1, ?_, ?_, rfl, rfl,
    fun i n9 n10 => (r _ _ _ i n9 n10).trans (r _ _ _ i n9 n10), ?_, ?_, runFirst, runBack, rfl, rfl⟩
  · rw [List.length_append, a.2, back.2]
  · change mid.pc + 8#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  · intro i
    let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
    have ih := i.isLt
    have jj : i.val / 8 < 4 := by omega
    have eq : 8 * (i.val / 8) + j.val = i.val := by dsimp [j]; omega
    let off := BitVec.ofNat 64 (8 * (i.val / 8))
    let lane := BitVec.ofNat 64 j.val
    have offset : off + lane = BitVec.ofNat 64 i.val := by
      change BitVec.ofNat 64 (8 * (i.val / 8)) + BitVec.ofNat 64 j.val = _
      rw [← BitVec.ofNat_add, eq]
    have dst : dest.base + off + lane = b.scratch.base + 96#64 + BitVec.ofNat 64 i.val := by
      rw [BitVec.add_assoc, offset]
      rfl
    have src : ready.sp + 160#64 + off + lane = localStack s + 160#64 + BitVec.ofNat 64 i.val := by
      rw [BitVec.add_assoc (ready.sp + 160#64), offset, sp]
    have byte : (writeWords ready.mem dest.base words 4).read8 (dest.base + off + lane) =
        ready.mem.read8 (ready.sp + 160#64 + off + lane) :=
      (writeWords_byte ready.mem dest.base words 4 (i.val / 8) j jj (by decide)).trans
        (read64_byte ready.mem (ready.sp + 160#64 + off) j)
    rw [dst, src] at byte
    rw [whole]
    exact byte
  · intro p outside
    rw [whole]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid p outside)

theorem ExpandCall.copy_previous {base s b prk info length ready events} (c : ExpandCall base s b prk info length)
    (room : ExpandRoom b info length) (prior : LinkedExecution base s events ready)
    (pc : ready.pc = routineAddress base expand + 0x128#64) (sp : ready.sp = localStack s)
    (live : ready.status = .Running) (scratch : ready.readReg64 .x21 = b.scratch.base) :
    ∃ out obs, LinkedExecution base ready obs out ∧ obs.length = 4 ∧
      out.pc = routineAddress base expand + 0x138#64 ∧ out.sp = ready.sp ∧ out.status = ready.status ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 →
        out.readReg64 (.gpr r) = ready.readReg64 (.gpr r)) ∧
      (∀ i : Fin 32, out.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
        ready.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val)) ∧
      MemoryFrame (regionSlice b.scratch 96 32).Contains ready.mem out.mem ∧
      runRange expand 0x128 2 ready = some (graftPreviousPair ready 160#64 96#64) ∧
      runRange expand 0x130 2 (graftPreviousPair ready 160#64 96#64) = some out ∧
      obs = rangeEvents expand 0x128 2 ready ++ rangeEvents expand 0x130 2 (graftPreviousPair ready 160#64 96#64) ∧
      out = graftPreviousPair (graftPreviousPair ready 160#64 96#64) 176#64 112#64 := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.copy_previous room prior.grants (prior.keeps_code _ c.executable) pc sp live scratch
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
