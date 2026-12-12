import Proofs.KzgFrPow.RISCVSetup
import Proofs.KzgFrInverse.RISCVCopyMemory

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Kzg.FrInverse.RISCV64 (copyIterations copy_iterations_reach copy_iterations_keep copy_at_addresses)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)

def firstCursors (s : CPU) := run saveAndCopyCursors s
def baseCopied (s : CPU) := copyIterations 4 (firstCursors s)
def oneCursors (s : CPU) := run literalAndCopyCursors (baseCopied s)
def oneCopied (s : CPU) := copyIterations 4 (oneCursors s)
def initialized (s : CPU) := initialBit.step (oneCopied s)

theorem first_copy_end (s : CPU) :
    (baseCopied s).pc = s.pc + 30#64 ∧ (baseCopied s).reg 2#5 = s.reg 2#5 ∧
      (baseCopied s).reg 9#5 = s.reg 12#5 ∧ (baseCopied s).reg 18#5 = s.reg 11#5 := by
  obtain ⟨pc, sp, dst, exp, _, _, count, _⟩ := input_copy_cursors s
  obtain ⟨finish, _⟩ := copy_iterations_reach (n := 4) (firstCursors s) (by decide) (by decide) count
  have movePC : (baseCopied s).pc = s.pc + 30#64 := by
    change (copyIterations 4 (firstCursors s)).pc = _
    rw [finish, show (firstCursors s).pc = s.pc + 12#64 from pc, BitVec.add_assoc]
    rfl
  refine ⟨movePC, ?_, ?_, ?_⟩
  · exact (copy_iterations_keep 4 (firstCursors s) 2#5 (by decide) (by decide) (by decide) (by decide)).trans sp
  · exact (copy_iterations_keep 4 (firstCursors s) 9#5 (by decide) (by decide) (by decide) (by decide)).trans dst
  · exact (copy_iterations_keep 4 (firstCursors s) 18#5 (by decide) (by decide) (by decide) (by decide)).trans exp

theorem initialized_registers {base : Addr} (s : CPU) (start : s.pc = base + 0x1c#64) :
    (initialized s).pc = base + 0x60#64 ∧ (initialized s).reg 19#5 = 255#64 ∧
      (initialized s).reg 2#5 = s.reg 2#5 ∧ (initialized s).reg 9#5 = s.reg 12#5 ∧
      (initialized s).reg 18#5 = s.reg 11#5 := by
  obtain ⟨firstPC, firstSP, firstDest, firstExp⟩ := first_copy_end s
  have nextPC : (baseCopied s).pc = base + 0x3a#64 := by rw [firstPC, start, BitVec.add_assoc]; rfl
  obtain ⟨onePC, oneSP, oneDest, oneExp, _, _, count, _⟩ := literal_copy_cursors (baseCopied s) nextPC
  obtain ⟨copyPC, _⟩ := copy_iterations_reach (n := 4) (oneCursors s) (by decide) (by decide) count
  obtain ⟨endPC, count, endDest, endExp, endSP, _⟩ := init_scan_index (oneCopied s)
  have finished : (initialized s).pc = base + 0x60#64 := by
    change (initialBit.step (oneCopied s)).pc = _
    rw [endPC]
    change (copyIterations 4 (oneCursors s)).pc + 4#64 = _
    rw [copyPC, show (oneCursors s).pc = base + 0x4a#64 from onePC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have kept (r : Reg) (a : r ≠ 28#5) (b : r ≠ 29#5) (c : r ≠ 30#5) (d : r ≠ 7#5) :
      (oneCopied s).reg r = (oneCursors s).reg r := copy_iterations_keep 4 _ r a b c d
  exact ⟨finished, count,
    endSP.trans ((kept 2#5 (by decide) (by decide) (by decide) (by decide)).trans (oneSP.trans firstSP)),
    endDest.trans ((kept 9#5 (by decide) (by decide) (by decide) (by decide)).trans (oneDest.trans firstDest)),
    endExp.trans ((kept 18#5 (by decide) (by decide) (by decide) (by decide)).trans (oneExp.trans firstExp))⟩

private theorem copy_resolved_cursors (u : CPU) (src dst : Addr) (m : Arm64.Memory)
    (sourceAddr : u.reg 29#5 = src) (targetAddr : u.reg 30#5 = dst) (memory : u.mem = m)
    (source : (copyRegion src 4).Valid) (target : (copyRegion dst 4).Valid)
    (apart : (copyRegion src 4).Disjoint (copyRegion dst 4)) :
    (copyIterations 4 u).mem = writeWords m dst (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 4 := by
  have source' : (copyRegion (u.reg 29#5) 4).Valid := by rwa [sourceAddr]
  have target' : (copyRegion (u.reg 30#5) 4).Valid := by rwa [targetAddr]
  have apart' : (copyRegion (u.reg 29#5) 4).Disjoint (copyRegion (u.reg 30#5) 4) := by
    rwa [sourceAddr, targetAddr]
  rw [copy_at_addresses 4 u source' target' apart', sourceAddr, targetAddr, memory]

theorem base_copy_memory (s : CPU) (source : (copyRegion (s.reg 10#5) 4).Valid)
    (target : (copyRegion (s.reg 2#5 + 32#64) 4).Valid)
    (apart : (copyRegion (s.reg 10#5) 4).Disjoint (copyRegion (s.reg 2#5 + 32#64) 4)) :
    (baseCopied s).mem = writeWords s.mem (s.reg 2#5 + 32#64)
      (fun i => s.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i))) 4 := by
  obtain ⟨_, _, _, _, sourceAddr, targetAddr, _, mem⟩ := input_copy_cursors s
  exact copy_resolved_cursors (firstCursors s) _ _ _ sourceAddr targetAddr mem source target apart

theorem initialized_memory {base : Addr} (s : CPU) (start : s.pc = base + 0x1c#64)
    (source : (copyRegion (base + BitVec.ofNat 64 riscvOneOffset) 4).Valid)
    (target : (copyRegion (s.reg 2#5) 4).Valid)
    (apart : (copyRegion (base + BitVec.ofNat 64 riscvOneOffset) 4).Disjoint (copyRegion (s.reg 2#5) 4)) :
    (initialized s).mem = writeWords (baseCopied s).mem (s.reg 2#5)
      (fun i => (baseCopied s).mem.read64 ((base + BitVec.ofNat 64 riscvOneOffset) + BitVec.ofNat 64 (8 * i))) 4 := by
  obtain ⟨pc, stack, _, _⟩ := first_copy_end s
  have nextPC : (baseCopied s).pc = base + 0x3a#64 := by rw [pc, start, BitVec.add_assoc]; rfl
  obtain ⟨_, _, _, _, sourceAddr, targetAddr, _, mem⟩ := literal_copy_cursors (baseCopied s) nextPC
  have dest : (oneCursors s).reg 30#5 = s.reg 2#5 := targetAddr.trans stack
  have entered : (initialized s).mem = (oneCopied s).mem := (init_scan_index (oneCopied s)).2.2.2.2.2
  rw [entered]
  exact copy_resolved_cursors (oneCursors s) _ _ _ sourceAddr dest mem source target apart

end Crypto.Kzg.FrPow.RISCV64
