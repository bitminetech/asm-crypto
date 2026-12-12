import Proofs.Ed25519PointDecode.ARM64Reject

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (runDecoded)

def readInput : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
   .ldp .W64 false .x9 .x10 (.Offset .x0 0#64),
   .ldp .W64 false .x11 .x12 (.Offset .x0 16#64),
   .bitfield .W64 .UBFM .x20 .x12 63 63,
   .logicalImm .W64 .AND .x12 .x12 9223372036854775807#64]

def writeOrdinate : List Instr :=
  [.stp .W64 .x9 .x10 (.Offset .sp 0#64),
   .stp .W64 .x11 .x12 (.Offset .sp 16#64)]

theorem input_decodes :
    ((List.range 7).mapM fun i => decodeAt program (32 + 4 * i)) =
      some (readInput ++ writeOrdinate) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem readInput_effect (s : State)
    (lo : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (midLo : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (midHi : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (hi : s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true) :
    let t := runDecoded readInput s
    let a := s.readReg64 .x0
    let d := s.mem.read64 (a + 24#64)
    t.pc = s.pc + 20#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x19 = s.readReg64 .x1 ∧ t.readReg64 .x9 = s.mem.read64 a ∧
    t.readReg64 .x10 = s.mem.read64 (a + 8#64) ∧ t.readReg64 .x11 = s.mem.read64 (a + 16#64) ∧
    t.readReg64 .x12 = ((d <<< 1) >>> 1) ∧ t.readReg64 .x20 = (d >>> 63) := by
  change s.mem.canRead (s.regs.regs 0#5) 8 = true at lo
  change s.mem.canRead (s.regs.regs 0#5 + 8#64) 8 = true at midLo
  change s.mem.canRead (s.regs.regs 0#5 + 16#64) 8 = true at midHi
  change s.mem.canRead (s.regs.regs 0#5 + 24#64) 8 = true at hi
  simp (config := { decide := true }) [readInput, runDecoded, execInstWithSvc, execLdp, execLogicalShift,
    execLogicalImm, evalLogical, shiftVal, shift64, execBitfield, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x9, Reg.x10, Reg.x11,
    Reg.x12, Reg.x19, Reg.x20, BitVec.add_assoc, lo, midLo, midHi, hi]
  constructor
  · generalize s.mem.read64 (s.regs.regs 0#5 + 24#64) = d
    bv_kernel
  · simp (config := { decide := true }) [evalBitfield]

theorem writeOrdinate_effect (s : State) (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite s.sp 8 = true)
    (w1 : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (w3 : s.mem.canWrite (s.sp + 24#64) 8 = true) :
    let t := runDecoded writeOrdinate s
    t.pc = s.pc + 8#64 ∧ t.regs = s.regs ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.mem = (((s.mem.write64 s.sp (s.readReg64 .x9)).write64
      (s.sp + 8#64) (s.readReg64 .x10)).write64 (s.sp + 16#64) (s.readReg64 .x11)).write64
      (s.sp + 24#64) (s.readReg64 .x12) := by
  have alignment : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  simp [writeOrdinate, runDecoded, execInstWithSvc, execStp, MemWidth.bytes, Memory.writeSized,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, alignment, State.setMem,
    State.advancePC, State.readReg64, State.spAligned, BitVec.add_assoc, w0, w1, w2, w3]

def preparedInput (s : State) : State := runDecoded writeOrdinate (runDecoded readInput s)

theorem preparedInput_range (s : State)
    (lo : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (midLo : s.mem.canRead (s.readReg64 .x0 + 8#64) 8 = true)
    (midHi : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (hi : s.mem.canRead (s.readReg64 .x0 + 24#64) 8 = true)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite s.sp 8 = true)
    (w1 : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (w3 : s.mem.canWrite (s.sp + 24#64) 8 = true) :
    let a := s.mem.read64 (s.readReg64 .x0)
    let b := s.mem.read64 (s.readReg64 .x0 + 8#64)
    let c := s.mem.read64 (s.readReg64 .x0 + 16#64)
    let d := s.mem.read64 (s.readReg64 .x0 + 24#64)
    let value := assemble a.toNat b.toNat c.toNat d.toNat
    let t := preparedInput s
    (t.readReg64 .x20).toNat = value / 2 ^ 255 ∧
    (runRange t).pc = s.pc + (if PointEncode.prime ≤ value % 2 ^ 255 then 680#64 else 60#64) ∧
    (runRange t).mem = t.mem ∧ (runRange t).sp = s.sp ∧ (runRange t).status = s.status := by
  obtain ⟨pcRead, memRead, spRead, statusRead, _, aRead, bRead, cRead, dRead, sign⟩ :=
    readInput_effect s lo midLo midHi hi
  obtain ⟨pcWrite, regs, spWrite, statusWrite, _⟩ :=
    writeOrdinate_effect (runDecoded readInput s)
      (by simpa only [State.spAligned, spRead] using aligned)
      (by simpa only [memRead, spRead] using w0) (by simpa only [memRead, spRead] using w1)
      (by simpa only [memRead, spRead] using w2) (by simpa only [memRead, spRead] using w3)
  have sameReg (r : BitVec 5) :
      (preparedInput s).readReg64 (.gpr r) = (runDecoded readInput s).readReg64 (.gpr r) := by
    simp only [preparedInput, State.readReg64, regs]
  have masked : ((preparedInput s).readReg64 .x12).toNat < 2 ^ 63 := by
    rw [sameReg 12#5, dRead, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    omega
  have pc : (preparedInput s).pc = s.pc + 28#64 := by
    simp only [preparedInput, pcWrite, pcRead, BitVec.add_assoc, BitVec.reduceAdd]
  obtain ⟨edge, mem, sp, status⟩ := runRange_effect (preparedInput s) masked
  dsimp only
  refine ⟨?_, ?_, mem, sp.trans (spWrite.trans spRead), status.trans (statusWrite.trans statusRead)⟩
  · rw [sameReg 20#5, sign]
    exact (split_top _ _ _ _).1.symm
  · rw [edge, pc, sameReg, sameReg, sameReg, sameReg]
    simp only [aRead, bRead, cRead, dRead, ← (split_top _ _ _ _).2]
    split <;> simp only [BitVec.add_assoc, BitVec.reduceAdd]

end Crypto.Ed25519.PointDecode.ARM64
