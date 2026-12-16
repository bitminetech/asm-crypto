import Proofs.KzgEvaluate.ARMLiteral
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

theorem Running.accAddress (r : Running c s) : s.sp + 32#64 = (acc c.frame).base := by
  rw [r.regs.stack];rfl

open Crypto.P256.ModAdd.ARM64 (WriteBlock)

theorem Running.localWrite (r : Running c s) : WriteBlock s.mem (s.sp + 32#64) := by
  rw [r.accAddress]
  have l := r.active.ready.layout
  exact r.active.ready.writable l.accumulator.toBlock (fun p hp => .inl (l.accInside p hp))

theorem Running.localAligned (r : Running c s) : s.spAligned = true := by
  apply beq_iff_eq.mpr
  rw [r.regs.stack]
  exact BatchInverse.ARM64.mask_of_aligned _ r.active.ready.layout.stack

theorem literal_public (h : Running c s) (g : Running d t) (b : Bool)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    literalEvents b s = literalEvents b t ∧ (literalEvents b s).length ≤ 7 := by
  have sa := h.localAligned
  have ta := g.localAligned
  simp only [State.spAligned,beq_iff_eq] at sa ta
  obtain ⟨a₁,b₁,c₁,d₁⟩ := h.localWrite
  obtain ⟨a₂,b₂,c₂,d₂⟩ := g.localWrite
  simp (config := {decide := true}) [BitVec.add_assoc,sp] at a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
  cases b <;> simp (config := {decide := true}) [literalEvents,literalCode,exponent_bytes,reciprocal_bytes,
    exponentOps,reciprocalOps,execMoveWide,decodedEvents,instructionObservation,dataAccesses,
    MemWidth.bytes,runDecoded,execInstWithSvc,execStp,State.spAligned,checkAddrSPAligned,
    AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.writeSized,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.setPC,State.setMem,State.advancePC,RegFile.read,RegFile.write,
    BitVec.add_assoc,pc,sp,ta,a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂]

end Crypto.Kzg.Evaluate.ARM64
