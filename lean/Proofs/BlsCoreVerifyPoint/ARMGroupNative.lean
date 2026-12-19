import Proofs.BlsG2InSubgroup.ARMComplete
import Proofs.BlsG2InSubgroup.ARMOriginal
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsCoreVerifyPoint.ARMGroupSite

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (aligned_plus flip)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsG2InSubgroup (Callee Buffers locations workRegion)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsG2InSubgroup.ARM64 (loc slot flagRegion usage frame low)

open Crypto.BlsG2InSubgroup.ARM64 (Resources scopeAt imageRegion constants LinkedTables)

open Crypto.BlsG2InSubgroup.ARM64 (Same Complete native_pair stepsBound inputPoint clipped)
open Crypto.BlsG2InSubgroup (test bit)
open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.Baseline (CallAccess)
open Crypto.BlsG2Mul.ARM64 (read_view)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

structure GroupAnswer (s t : State) : Prop where
  returned : ReturnedTo s t
  reply : (memory t).read64 (s.readReg64 .x1) =
    bit (BlsG2InSubgroup.test (BlsG2Double.decode (BlsG2Double.readPoint (memory s) (s.readReg64 .x0))))

structure GroupRun (base : Address) (s : State) (e : List InstructionObservation) (t : State) : Prop where
  run : Crypto.BlsG2InSubgroup.ARM64.LinkedExecution base s e t
  owned : ∀ x ∈ e, CallAccess (scopeAt base s) (observedAccessEvent x)
  frame : ∀ p, ¬(scopeAt base s).exclusive p → t.mem.cells p = s.mem.cells p
  platform : BlsG2MulNegX.ARM64.Platform s t

theorem restore_group (c : Resources base) {small : State} {e : List InstructionObservation}
    (h : Complete (clipped c) small e) :
    ∃ out, GroupRun base c.cpu e out ∧ GroupAnswer c.cpu out := by
  have seen : (clipped c).cpu = view (scopeAt base c.cpu) c.cpu := rfl
  have rights := h.path.borrowed_accesses (clipped c).permissions
  obtain ⟨out,path,last,frame⟩ := restore_linked_path h.path c.cpu seen
  have value : out.mem.read64 (c.cpu.readReg64 .x1) = bit (BlsG2InSubgroup.test (inputPoint c.cpu)) := by
    have expected := h.value
    rw [last,seen] at expected
    simpa only [inputPoint,loc,read_view,view_mem,view_reg,view_sp,restricted_read64] using expected
  rw [last] at h
  exact ⟨out,⟨path,rights,frame,⟨h.platform.regs,h.platform.vectors,h.platform.fpsr,h.platform.threadPointer⟩⟩,⟨⟨h.caller.returns,h.caller.stack,h.caller.saved 2,h.caller.saved 3,h.caller.saved 4,h.caller.saved 5,h.caller.saved 6,
    h.caller.live⟩,value⟩⟩

theorem group_native (c d : Resources base) (same : Same c.cpu d.cpu) :
    ∃ e u v, e.length ≤ stepsBound ∧ GroupRun base c.cpu e u ∧ GroupRun base d.cpu e v ∧
      GroupAnswer c.cpu u ∧ GroupAnswer d.cpu v := by
  have both : Same (clipped c).cpu (clipped d).cpu := ⟨same.stack,same.src,same.flag,same.link⟩
  obtain ⟨_,_,_,n,left,right⟩ := native_pair _ _ both
  obtain ⟨u,x,r⟩ := restore_group c left
  obtain ⟨v,y,q⟩ := restore_group d right
  exact ⟨_,u,v,n,x,y,r,q⟩

#print axioms restore_group
#print axioms group_native

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
