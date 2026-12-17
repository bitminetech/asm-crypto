import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMScreenReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace Placement

theorem permissions (ready : b.Ready q) (rights : AccessRights b stk fixed s) :
    PlacementGrants s b := by
  obtain ⟨v,sub⟩ := ready.inside b.request (by simp)
  have w (i : Nat) (h : i + 8 ≤ 56) :=
    rights.store v (fun p hit => .inr (.inl (sub p hit))) i h
  refine ⟨rights.header ready.commitments (by simp [Buffers.shared]) 8 (by decide),
    rights.header ready.commitmentIndices (by simp [Buffers.shared]) 8 (by decide),
    rights.header ready.cellIndices (by simp [Buffers.shared]) 8 (by decide),
    rights.header ready.cells (by simp [Buffers.shared]) 8 (by decide),
    rights.header ready.proofs (by simp [Buffers.shared]) 8 (by decide),
    by simpa using w 0 (by decide),
    w 8 (by decide),
    w 16 (by decide),
    w 24 (by decide),
    w 32 (by decide),
    w 40 (by decide),
    w 48 (by decide)⟩

theorem trace_same (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.pc = u.pc) (level : s.sp = u.sp)
    (p : PlacementGrants s b) (d : PlacementGrants u b) :
    Block.request.trace s = Block.request.trace u := by
  rw [Block.trace,Block.trace,Block.code,request_bytes]
  have acommitments := a.commitments
  have acommitmentIndices := a.commitmentIndices
  have acellIndices := a.cellIndices
  have acells := a.cells
  have aproofs := a.proofs
  have adest := a.dest
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at acommitments acommitmentIndices acellIndices acells aproofs adest
  have ccommitments := c.commitments
  have ccommitmentIndices := c.commitmentIndices
  have ccellIndices := c.cellIndices
  have ccells := c.cells
  have cproofs := c.proofs
  have cdest := c.dest
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at ccommitments ccommitmentIndices ccellIndices ccells cproofs cdest
  obtain ⟨r0,r1,r2,r3,r4,w0,w1,w2,w3,w4,w5,w6⟩ := p
  obtain ⟨d0,d1,d2,d3,d4,f0,f1,f2,f3,f4,f5,f6⟩ := d
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
      execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,
      execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
      State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
      BitVec.add_assoc,
      requestOps,pos,level,execStp,execStr,Memory.writeSized,State.setMem,execMoveWide,
      r0,r1,r2,r3,r4,w0,w1,w2,w3,w4,w5,w6,d0,d1,d2,d3,d4,f0,f1,f2,f3,f4,f5,f6,
      acommitments,acommitmentIndices,acellIndices,acells,aproofs,adest,
      ccommitments,ccommitmentIndices,ccellIndices,ccells,cproofs,cdest]

theorem preserved (a : LengthInputs s b q) (p : PlacementGrants s b) :
    FixedCPU s (installed s) := by
  rw [installed,request_bytes]
  obtain ⟨r0,r1,r2,r3,r4,w0,w1,w2,w3,w4,w5,w6⟩ := p
  have h0 := a.commitments
  have h1 := a.commitmentIndices
  have h2 := a.cellIndices
  have h3 := a.cells
  have h4 := a.proofs
  have hd := a.dest
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at h0 h1 h2 h3 h4 hd
  constructor <;> simp (config := {decide := true}) [requestOps,runDecoded,execInstWithSvc,execLdr,execStr,
    execStp,execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,execMoveWide,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,h0,h1,h2,h3,h4,hd,
    r0,r1,r2,r3,r4,w0,w1,w2,w3,w4,w5,w6]

#print axioms preserved
#print axioms trace_same
end Placement
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
