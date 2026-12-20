import Proofs.BlsFastAggregateVerifyCached.ARMLoop
import Proofs.BlsFastAggregateVerifyCached.ARMGuardReplay
import Proofs.BlsFastAggregateVerifyCached.Boundary

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


open EthLib.Cryptography.Bls (G1 Fp)
variable {fast : Bool}

variable {keys : KeyTable} {c : Cache} {n i : Nat} {tail : List Nat} {point : G1 Fp}

theorem guard_memory (s : State) : memory (guarded s) = memory s := rfl

theorem guard_stack (s : State) : (guarded s).sp = s.sp := rfl

theorem guard_pc (s : State) : (guarded s).pc =
    if (indexWord s).toNat < (limitWord s).toNat then s.pc+16#64
    else s.pc+480#64 := by split <;> simp_all [guarded,State.setPC]

theorem guard_regs {left : Nat} (r : LoopRegs l msg n left s) :
    LoopRegs l msg (n+1) left (guarded s) := by
  cases r
  constructor <;> simp_all (config := {decide := true}) [guarded,State.readReg64,State.writeReg64,State.setPC,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write,Table.index_next]

theorem guard_fixed (s : State) : BlsCoreVerify.ARM64.Stages.Fixed fast s (guarded s) :=
  ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

theorem guard_live (s : State) : (guarded s).status = s.status := rfl

theorem Resident.advance {left : Nat} (h : Resident l msg fast a n left s) :
    Resident l msg fast a (n+1) left (guarded s) := by
  refine ⟨guard_regs h.regs,(guard_stack s).trans h.sp,by rw [guard_memory];exact h.saved,
    (guard_live s).trans h.live,h.fixed.trans (guard_fixed _)⟩

variable (g : LoopTop l msg base fast a keys n (i::tail) point c s)
include g

theorem LoopTop.index : indexWord s = (memory s).read64 (l.table.index n).base := by
  rw [indexWord,g.current.regs.cursor]
  rfl

theorem LoopTop.limit : limitWord s = (memory s).read64 (l.table.cache.base+24#64) := by
  rw [limitWord,g.current.regs.cache]
  rfl

theorem LoopTop.test (v : l.table.Valid) :
    (guarded s).pc = if i < l.table.count then base + 200#64
      else base + BitVec.ofNat 64 (reportOffset false) := by
  rw [guard_pc,g.index,g.limit,g.pc]
  simp only [g.data.table.test v g.progress,BitVec.add_assoc]
  rfl

theorem LoopTop.accessed : (guarded s).readReg64 .x9 = BitVec.ofNat 64 i := by
  have get : (guarded s).readReg64 .x9 = indexWord s := by
    simp (config := {decide := true}) [guarded,State.readReg64,State.writeReg64,State.setPC,State.setPState,Arm64.RegFile.read,Arm64.RegFile.write]
  rw [get,g.index,g.data.table.current g.progress]

#print axioms guard_memory
#print axioms guard_stack
#print axioms guard_pc
#print axioms guard_regs
#print axioms guard_fixed
#print axioms guard_live
#print axioms Resident.advance
#print axioms LoopTop.index
#print axioms LoopTop.limit
#print axioms LoopTop.test
#print axioms LoopTop.accessed

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
