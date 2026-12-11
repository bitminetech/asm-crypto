import Proofs.BlsG2Neg.ARM64Result
import Proofs.BlsG2Neg.RISCV64PrefixGrants

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpNeg (modulusWords ofLE_words)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Neg (copyRegion written_cells_outside)
open Crypto.BlsG1Neg.ARM64 (words_from_cells)
open Crypto.BlsG1Neg.RISCV64 (frameBase frameMemory)
open Crypto.BlsG2Neg.ARM64 (coefficients_from_cells)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute

theorem Invocation.memory_prepared {base : Addr} (c : Invocation base) :
    (prepared c.cpu).mem =
      writeCoordinate (writeCoordinate (frameMemory c.cpu) (source c.cpu) (destination c.cpu))
        (source c.cpu + 192#64) (destination c.cpu + 192#64) := by
  have zero (p : Addr) : coordinate p 0 = p := BitVec.add_zero p
  exact prepared_memory c.cpu
    (by simpa only [coordinateRegion, zero] using coordinate_valid c.inputExtent 0)
    (by simpa only [coordinateRegion, zero] using coordinate_valid c.outputExtent 0)
    (coordinate_valid c.inputExtent 2) (coordinate_valid c.outputExtent 2)
    (by simpa only [coordinateRegion, zero] using coordinate_alias c.inputExtent c.outputExtent c.sameOrDisjoint 0) (coordinate_alias c.inputExtent c.outputExtent c.sameOrDisjoint 2)

private theorem coordinate_outside (m : Arm64.Memory) (src dst p : Addr)
    (extent : (copyRegion dst 12).Valid) (outside : ¬(copyRegion dst 12).Contains p) :
    (writeCoordinate m src dst).cells p = m.cells p :=
  written_cells_outside (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) extent outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 750000 in
theorem Invocation.prepared_preserves {base p : Addr} (c : Invocation base)
    (stack : ¬(frameRegion c.cpu).Contains p)
    (x : ¬(coordinateRegion (destination c.cpu) 0).Contains p)
    (z : ¬(coordinateRegion (destination c.cpu) 2).Contains p) :
    (prepared c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have zero (p : Addr) : coordinate p 0 = p := BitVec.add_zero p
  have outside : ¬(copyRegion (destination c.cpu) 12).Contains p := by
    simpa only [coordinateRegion, zero] using x
  have extentX : (copyRegion (destination c.cpu) 12).Valid := by
    simpa only [coordinateRegion, zero] using coordinate_valid c.outputExtent 0
  have extent : (copyRegion (frameBase c.cpu) 13).Valid := by
    have frame := c.ownFrameValid
    change (frameBase c.cpu).toNat + 112 ≤ 2^64 at frame
    change (frameBase c.cpu).toNat + 104 ≤ 2^64
    omega
  have saved : (frameMemory c.cpu).cells p = c.cpu.mem.cells p :=
    written_cells_outside (m := c.cpu.mem) (dst := frameBase c.cpu) (n := 13)
      (fun i => c.cpu.reg (saved[i]?.getD 0#5)) extent (fun h => stack (c.ownFrameInside (by
      change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 104 at h
      change (frameBase c.cpu).toNat ≤ p.toNat ∧ p.toNat < (frameBase c.cpu).toNat + 112
      omega)))
  have xCopy := coordinate_outside (frameMemory c.cpu) (source c.cpu) (destination c.cpu) p extentX outside
  have zCopy := coordinate_outside (writeCoordinate (frameMemory c.cpu) (source c.cpu) (destination c.cpu))
    (source c.cpu + 192#64) (destination c.cpu + 192#64) p (coordinate_valid c.outputExtent 2) z
  exact (congrArg (fun m : Arm64.Memory => m.cells p) c.memory_prepared).trans (zCopy.trans (xCopy.trans saved))

theorem Invocation.prepared_shared {base p : Addr} (c : Invocation base)
    (shared : (scope base c.cpu).shared p) :
    (prepared c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have outside := c.separation p shared
  exact c.prepared_preserves (fun inside => outside (.inr inside))
    (fun inside => outside (.inl (coordinate_inside c.outputExtent 0 inside)))
    (fun inside => outside (.inl (coordinate_inside c.outputExtent 2 inside)))

def called (s : CPU) : CPU := call.step (prepared s)

private theorem call_effect (base : Addr) (s : CPU) (whereCall : s.pc = callPC base) :
    call.step s = {s.put 1#5 (resume base) with pc := calleeBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 (riscvFp2NegDelta - riscvCallOffset)} = _
  rw [whereCall, callee_address, resume_pc]

theorem called_effect {base : Addr} (c : Invocation base) :
    called c.cpu = {(prepared c.cpu).put 1#5 (resume base) with pc := calleeBase base} := by
  apply call_effect
  rw [prepared_pc, c.pc]
  rfl


structure Ready {base : Addr} (c : Invocation base) : Prop where
  link : (called c.cpu).reg 1#5 = resume base
  source : (called c.cpu).reg 10#5 = coordinate (RISCV64.source c.cpu) 1
  destination : (called c.cpu).reg 11#5 = coordinate (RISCV64.destination c.cpu) 1
  stack : (called c.cpu).reg 2#5 = frameBase c.cpu
  pc : (called c.cpu).pc = calleeBase base
  memory : (called c.cpu).mem = (prepared c.cpu).mem
  input : readCoefficients (called c.cpu).mem ((called c.cpu).reg 10#5) =
    readCoefficients c.cpu.mem (coordinate (RISCV64.source c.cpu) 1)
  constant : memoryWords (called c.cpu) (poolRegion base).base = modulusWords
  canonical : (readCoefficients (called c.cpu).mem ((called c.cpu).reg 10#5)).canonical

private theorem call_registers (s : CPU) (whereTo whereBack : Addr) :
    let out := {s.put 1#5 whereBack with pc := whereTo}
    out.reg 1#5 = whereBack ∧ out.reg 11#5 = s.reg 11#5 ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [CPU.reg, CPU.put]

private theorem call_memory (s : CPU) (whereTo whereBack : Addr) :
    ({s.put 1#5 whereBack with pc := whereTo} : CPU).mem = s.mem := rfl

private theorem call_program_counter (s : CPU) (whereTo whereBack : Addr) :
    ({s.put 1#5 whereBack with pc := whereTo} : CPU).pc = whereTo := rfl

theorem memory_words_view (s : CPU) (address : Addr) :
    memoryWords s address = readWords s.mem address := rfl

set_option maxRecDepth 8192 in
theorem ready_call {base : Addr} (c : Invocation base) : Ready c := by
  have registers := call_registers (prepared c.cpu) (calleeBase base) (resume base)
  obtain ⟨dst, src, sp⟩ := prepared_registers c.cpu
  have link : (called c.cpu).reg 1#5 = resume base :=
    (congrArg (fun s : CPU => s.reg 1#5) (called_effect c)).trans registers.1
  have out : (called c.cpu).reg 11#5 = coordinate (destination c.cpu) 1 :=
    (congrArg (fun s : CPU => s.reg 11#5) (called_effect c)).trans (registers.2.1.trans dst)
  have input : (called c.cpu).reg 10#5 = coordinate (source c.cpu) 1 :=
    (congrArg (fun s : CPU => s.reg 10#5) (called_effect c)).trans (registers.2.2.1.trans src)
  have stack : (called c.cpu).reg 2#5 = frameBase c.cpu :=
    (congrArg (fun s : CPU => s.reg 2#5) (called_effect c)).trans (registers.2.2.2.trans sp)
  have before : (called c.cpu).mem = (prepared c.cpu).mem :=
    (congrArg CPU.mem (called_effect c)).trans (call_memory _ _ _)
  have y : readCoefficients (called c.cpu).mem ((called c.cpu).reg 10#5) =
      readCoefficients c.cpu.mem (coordinate (source c.cpu) 1) := by
    rw [input, before]
    apply coefficients_from_cells (coordinate_valid c.inputExtent 1)
    intro p inside
    exact c.prepared_preserves (fun h => c.frameSource p ⟨h, coordinate_inside c.inputExtent 1 inside⟩)
      (fun h => coordinate_disjoint c.inputExtent c.outputExtent c.sameOrDisjoint
        (i := 1) (j := 0) (by decide) p ⟨inside, h⟩)
      (fun h => coordinate_disjoint c.inputExtent c.outputExtent c.sameOrDisjoint
        (i := 1) (j := 2) (by decide) p ⟨inside, h⟩)
  have pc : (called c.cpu).pc = calleeBase base :=
    (congrArg CPU.pc (called_effect c)).trans (call_program_counter _ _ _)
  refine ⟨link, input, out, stack, pc, before, y, ?_, ?_⟩
  · rw [← c.pool, memory_words_view, memory_words_view, before]
    apply words_from_cells c.poolExtent
    intro p h
    exact c.prepared_shared (.inr (.inl h))
  · rw [y]
    have valid := c.point.2.1
    simpa only [pointAt, ValidCoordinate, Coefficients.bytes, Coefficients.canonical,
      Crypto.BlsFpNeg.Valid, ofLE_words] using valid

end Crypto.BlsG2Neg.RISCV64
