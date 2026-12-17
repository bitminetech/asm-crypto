import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestArgs
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}
open Crypto.HMACSHA256.ARM64 (decodedEvents)

namespace DigestArgs

def events (pc sp : Address) (b : Buffers) (q : Request) : Trace :=
  [⟨pc,pc+4#64,sp,sp,[]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
   ⟨pc+8#64,pc+12#64,sp,sp,[]⟩,
   ⟨pc+12#64,pc+16#64,sp,sp,[]⟩,
   ⟨pc+16#64,pc+20#64,sp,sp,[⟨false,b.request.base,8⟩]⟩,
   ⟨pc+20#64,pc+24#64,sp,sp,[⟨false,b.request.base+16#64,8⟩]⟩,
   ⟨pc+24#64,pc+28#64,sp,sp,[]⟩,
   ⟨pc+28#64,pc+32#64,sp,sp,[]⟩,
   ⟨pc+32#64,pc+36#64,sp,sp,[]⟩,
   ⟨pc+36#64,pc+40#64,sp,sp,[]⟩,
   ⟨pc+40#64,pc+44#64,sp,sp,[]⟩,
   ⟨pc+44#64,pc+48#64,sp,sp,[⟨true,(b.work q.m q.n).base,8⟩]⟩]

theorem observed (h : Working s b q q.m) (g : Grants s b q) :
    Block.hashArgs.trace s = events s.pc (s.sp) b q := by
  have place := h.dest
  have count := h.m
  have work := b.shifted_work q.m q.n
  rw [BitVec.add_assoc] at work
  rw [Block.trace,Block.code,hashArgs_bytes]
  obtain ⟨first,third,write⟩ := g
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at place count
  simp (config := {decide := true}) [events,hashArgsOps,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,
    execDataProc3,shiftVal,shift64,execLdr,execStr,execMoveWide,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,Memory.readSized,Memory.writeSized,State.setMem,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x9,Reg.x10,Reg.x11,Reg.x24,Reg.x26,
    BitVec.add_assoc,first,third,write,place,count,work]

#print axioms observed
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
