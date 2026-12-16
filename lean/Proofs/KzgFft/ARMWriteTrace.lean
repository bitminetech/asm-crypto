import Proofs.KzgFft.ARMOrdinary
import Proofs.KzgFft.ARMHalf

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
variable {b : Region}

open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b) : ReadBlock s.mem b.base := by
  have f := caller_region_read s.mem b z.valid (fun p hit => h.read p (z.readable p hit))
  exact ⟨by simpa using f 0 8 (by rw [z.width] <;> decide),f 8 8 (by rw [z.width] <;> decide),
    f 16 8 (by rw [z.width] <;> decide),f 24 8 (by rw [z.width] <;> decide)⟩

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.writable p) : WriteBlock s.mem b.base := by
  have f := caller_region_write s.mem b z.valid (fun p hit => h.write p (sub p hit))
  exact ⟨by simpa using f 0 8 (by rw [z.width] <;> decide),f 8 8 (by rw [z.width] <;> decide),
    f 16 8 (by rw [z.width] <;> decide),f 24 8 (by rw [z.width] <;> decide)⟩


theorem Running.aligned (h : Running c s) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  rw [h.regs.stack]
  exact BatchInverse.ARM64.mask_of_aligned _ h.active.ready.layout.stack


theorem half_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents halfWrite s = decodedEvents halfWrite t ∧ (decodedEvents halfWrite s).length ≤ 10 := by

  have guard {u : State} {b : Context} (r : Running b u) : WriteBlock u.mem u.sp := by
    rw [r.regs.stack]
    have o := r.active.ready.layout.temporary
    exact r.active.ready.writable o.toBlock (fun p hp => (o.writable p hp).symm)
  have w := guard h
  have v := guard k
  have a := h.aligned
  have b := k.aligned
  unfold State.spAligned at a b
  simp (config := {decide := true}) [halfWrite_bytes,halfWriteOps,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    execMoveWide,execAddSubShift,evalAddSub,shiftVal,shift64,addWithCarry64_sub,execDataProc2,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.writeSized,
    MemWidth.bytes,State.setMem,State.setPC,State.advancePC,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,RegFile.read,RegFile.write,State.spAligned,BitVec.add_assoc,w.first,w.second,
    w.third,w.fourth,v.first,v.second,v.third,v.fourth,a,b,canWrite_write64,pc] <;> simp [sp]

#print axioms half_trace
end Crypto.Kzg.Fft.ARM64
