import Proofs.BlsFastAggregateVerifyCached.ARMPeek
import Proofs.BlsFastAggregateVerifyCached.ARMHintPath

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


open Wrapper (hinted)
variable {fast : Bool}

variable {n left i : Nat} {keys : KeyTable} {c : Cache}
variable (r : Resident l msg fast a n left s)

include r in
theorem Resident.test : Resident l msg fast a n left (tested s) := by
  refine ⟨?_,r.sp,r.saved,r.live,r.fixed.trans ?_⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [tested,State.setPState,State.readReg64,Arm64.RegFile.read,State.setPC]
  · exact ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

include r in
theorem Resident.peek : Resident l msg fast a n left (peeked s) := by
  refine ⟨?_,r.sp,r.saved,r.live,r.fixed.trans ?_⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [peeked,State.setPState,State.readReg64,Arm64.RegFile.read,State.writeReg64,Arm64.RegFile.write,State.setPC]
  · exact ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

include r in
theorem Resident.hint : Resident l msg fast a n left (hinted s) := by
  refine ⟨?_,r.sp,r.saved,r.live,r.fixed.trans ?_⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [Wrapper.hinted,Wrapper.beforeSlot,slotState,keyState,State.advancePC,State.readReg64,Arm64.RegFile.read,State.writeReg64,Arm64.RegFile.write,State.setPC]
  · exact ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

include r in
theorem Resident.place : Resident l msg fast a n left (located s) := by
  refine ⟨?_,r.sp,r.saved,r.live,r.fixed.trans ?_⟩
  · have u := r.regs
    cases u
    constructor <;> simp_all (config := {decide := true}) [located,State.readReg64,Arm64.RegFile.read,State.writeReg64,Arm64.RegFile.write,State.setPC]
  · exact ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

theorem hint_index (s : State) : (hinted s).readReg64 .x9 = s.readReg64 .x9 := rfl
theorem hint_memory (s : State) : memory (hinted s) = memory s := rfl
theorem located_memory (s : State) : memory (located s) = memory s := rfl
theorem located_pc (s : State) : (located s).pc = s.pc+24#64 := rfl

include r in
theorem Resident.bases (e : l.table.Encoding keys c (memory s)) (i : Nat) :
    inputAt s (BitVec.ofNat 64 i) = (l.table.input i).base ∧
    slotAt s (BitVec.ofNat 64 i) = (l.table.slot i).base := by
  constructor
  · rw [inputAt,stride,r.regs.key,r.regs.cache]
    exact e.key_addr _
  · rw [slotAt,slots,r.regs.cache]
    exact e.slot_addr _

include r in
theorem Resident.addresses (e : l.table.Encoding keys c (memory s))
    (idx : s.readReg64 .x9 = BitVec.ofNat 64 i) :
    (located s).readReg64 .x27 = (l.table.input i).base ∧
    (located s).readReg64 .x28 = (l.table.slot i).base := by

  change inputAt s (s.readReg64 .x9) = _ ∧ slotAt s (s.readReg64 .x9) = _
  rw [idx]
  exact r.bases e i

#print axioms Resident.test
#print axioms Resident.peek
#print axioms Resident.hint
#print axioms Resident.place
#print axioms hint_index
#print axioms hint_memory
#print axioms located_memory
#print axioms located_pc
#print axioms Resident.bases
#print axioms Resident.addresses

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
