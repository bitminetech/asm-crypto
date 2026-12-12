import Proofs.BlsFp2SubStandard.RISCVStages

namespace Crypto.BlsFp2SubStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg reg_put)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFpSub.RISCV64.Standard (fullCode entry_serial modulusRegion)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpSub (subtractResidues)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2Add (read_words_after_disjoint_writes)

set_option maxRecDepth 10000

def frameMemory (s : CPU) := writeWords s.mem (frameBase s) (frameWord s) 4
def differenceLane (s : CPU) (hi : Bool) :=
  subtractResidues (readLimbs s.mem (lane (left s) hi).base) (readLimbs s.mem (lane (right s) hi).base)

def firstMemory (s : CPU) := Crypto.BlsFpNeg.ARM64.writeWords (frameMemory s) (destination s).base (differenceLane s false)
def finalMemory (s : CPU) := Crypto.BlsFpNeg.ARM64.writeWords (firstMemory s) (lane (destination s) true).base (differenceLane s true)

theorem folded_write (m : Crypto.RISCV64.Memory) (p : Addr) (w : Words) :
    Crypto.BlsFpNeg.ARM64.writeWords m p w = writeWords m p (nthWord w) 6 := rfl

theorem after_frame {base : Addr} (c : Resources base) (r : Region) (valid : r.Valid)
    (separate : (stack c.cpu).Disjoint r) (off : Nat) (fits : off + 48 ≤ r.bytes) :
    readLimbs (frameMemory c.cpu) (r.base + BitVec.ofNat 64 off) =
      readLimbs c.cpu.mem (r.base + BitVec.ofNat 64 off) := by
  exact read_words_after_disjoint_writes c.cpu.mem (stack c.cpu) r _ 4 (by change 32 ≤ 32; decide)
    c.stackReadable.extent valid separate off fits

theorem after_first {base : Addr} (c : Resources base) (r : Region) (valid : r.Valid)
    (stackSep : (stack c.cpu).Disjoint r) (outSep : (destination c.cpu).Disjoint r)
    (off : Nat) (fits : off + 48 ≤ r.bytes) :
    readLimbs (firstMemory c.cpu) (r.base + BitVec.ofNat 64 off) =
      readLimbs c.cpu.mem (r.base + BitVec.ofNat 64 off) := by
  unfold firstMemory
  rw [folded_write]
  exact (read_words_after_disjoint_writes (frameMemory c.cpu) (destination c.cpu) r _ 6 (by change 48 ≤ 96; decide)
    c.outExtent valid outSep off fits).trans (after_frame c r valid stackSep off fits)

structure Ready (s : CPU) (hi : Bool) (t : CPU) : Prop where
  pc : t.pc = childBase s.pc
  link : t.reg 1#5 = resume s.pc hi
  sp : t.reg 2#5 = (stack s).base
  a : t.reg 10#5 = (lane (left s) hi).base
  b : t.reg 11#5 = (lane (right s) hi).base
  out : t.reg 12#5 = (lane (destination s) hi).base
  savedA : t.reg 9#5 = (left s).base
  savedB : t.reg 18#5 = (right s).base
  savedOut : t.reg 19#5 = (destination s).base
  mem : t.mem = if hi then firstMemory s else frameMemory s

def lowEntry (s : CPU) := invoked s.pc false (entered s)
def lowDone (s : CPU) := runDecoded fullCode (lowEntry s)
def middle (s : CPU) := runDecoded prepareUpper (lowDone s)
def highEntry (s : CPU) := invoked s.pc true (middle s)
def highDone (s : CPU) := runDecoded fullCode (highEntry s)
def native (s : CPU) := returned (highDone s)

theorem entry_pc (s : CPU) : (entered s).pc = s.pc + BitVec.ofNat 64 (callOffset false) := rfl

theorem lower_ready (s : CPU) : Ready s false (lowEntry s) := by
  refine ⟨rfl, branch_link _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
    rw [lowEntry, branch_preserves_reg _ _ _ _ (by decide)] <;>
    simp (config := {decide := true}) [entered, lane, offset, Crypto.HMACSHA256.regionSlice,
      stack, left, right, destination, reg_put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

structure ScalarResult (s : CPU) (hi : Bool) (t : CPU) : Prop where
  mem : t.mem = if hi then finalMemory s else firstMemory s
  pc : t.pc = resume s.pc hi
  sp : t.reg 2#5 = (stack s).base
  savedA : t.reg 9#5 = (left s).base
  savedB : t.reg 18#5 = (right s).base
  savedOut : t.reg 19#5 = (destination s).base
  zero : t.reg 10#5 = 0#64

theorem resume_even {base : Addr} (c : Resources base) (hi : Bool) : (resume c.cpu.pc hi).toNat % 2 = 0 := by
  have even := c.placed.even .caller
  change c.cpu.pc.toNat % 2 = 0 at even
  cases hi <;> simp only [resume, callOffset, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.false_eq_true,
    ↓reduceIte, reduceCtorEq] <;> omega

set_option maxHeartbeats 1000000

attribute [local irreducible] fullCode

open private preserves_registers clobbers from Proofs.BlsFpSub.RISCVStandardEqual in
theorem scalar_result {base : Addr} (c : Resources base) {hi : Bool} {t : CPU} (r : Ready c.cpu hi t) :
    ScalarResult c.cpu hi (runDecoded fullCode t) := by
  have after (p : Region) (valid : p.Valid) (onStack : (stack c.cpu).Disjoint p)
      (onOutput : (destination c.cpu).Disjoint p) (off : Nat) (fits : off + 48 ≤ p.bytes) :
      readLimbs t.mem (p.base + BitVec.ofNat 64 off) = readLimbs c.cpu.mem (p.base + BitVec.ofNat 64 off) := by
    rw [r.mem]
    cases hi
    · exact after_frame c p valid onStack off fits
    · exact after_first c p valid onStack onOutput off fits
  have al : readLimbs t.mem (t.reg 10#5) = readLimbs c.cpu.mem (lane (left c.cpu) hi).base := by
    rw [r.a]
    exact after _ c.leftReadable.extent c.stackSepLeft c.outSepLeft _ (lane_fits hi)
  have br : readLimbs t.mem (t.reg 11#5) = readLimbs c.cpu.mem (lane (right c.cpu) hi).base := by
    rw [r.b]
    exact after _ c.rightReadable.extent c.stackSepRight c.outSepRight _ (lane_fits hi)
  have mod : readLimbs t.mem (t.pc + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset) = modulusWords := by
    rw [r.pc]
    have eq := after (constants c.cpu) c.tableReadable.extent c.stackSepTable c.outSepTable 0 (by change 48 ≤ 48; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at eq
    exact eq.trans c.poolMatches
  obtain ⟨mem, pc, sp, zero⟩ := entry_serial t mod
  refine ⟨?_, ?_, sp.trans r.sp, ?_, ?_, ?_, zero⟩
  · rw [mem, al, br, r.out, r.mem]
    have lo : (lane (destination c.cpu) false).base = (destination c.cpu).base := by
      change (destination c.cpu).base + 0#64 = _
      rw [BitVec.add_zero]
    cases hi
    · simp only [Bool.false_eq_true, if_false, lo, firstMemory, differenceLane]
    · rfl
  · rw [pc, r.link]
    exact aligned_link _ (resume_even c hi)
  · exact (preserves_registers t 9#5 (by decide +kernel)).trans r.savedA
  · exact (preserves_registers t 18#5 (by decide +kernel)).trans r.savedB
  · exact (preserves_registers t 19#5 (by decide +kernel)).trans r.savedOut

end Crypto.BlsFp2SubStandard.RISCV64
