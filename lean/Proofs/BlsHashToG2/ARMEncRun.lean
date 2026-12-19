import Proofs.BlsHashToG2.ARMEncSetup
import Proofs.BlsG1Compress.ARMStandardFieldCalls
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.BlsHashToG2Point.ARMRetain

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFpToBytes.ARM64.StandardCall.HashCaller

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsHashToG2Point.ARM64.Stages (linked_retained)

open Crypto.BlsHashToG2 (fieldAt chunk Packing)
open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.Baseline

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {i : Fin 4}
  {s t : Arm64.State} {log : List InstructionObservation}

structure Run (h : Ready l top base i s) (log : List InstructionObservation) (t : Arm64.State) : Prop where

  path : LinkedExecution (imageAt base) s log t
  live : t.status = .Running
  abi : ModeledCPUABI s t
  pc : t.pc = s.readReg64 .lr
  frame : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p
  bytes : (fieldAt t.mem l.output i).toList =
    reference (fieldAt s.mem (savedAt top 288) i)

variable {h : Ready l top base i s}

theorem Run.advance {m : Arm64.Memory} (r : Run h log t)
    (v : Packing l top 3296 288 i.val m s.mem) :
    Packing l top 3296 288 (i.val+1) m t.mem ∧
      Same s.mem t.mem (Crypto.HMACSHA256.stackRegion top 288) := by
  apply v.advance h.geometry (linked_retained r.path) _ r.bytes
  intro p dest stk
  apply r.frame
  have dst : outputRegion s = chunk l.output i := h.output
  have stackEq : stackRegion s =
      Crypto.HMACSHA256.stackRegion (savedAt top 288) 320 := by
    change (⟨s.sp - 320#64,320⟩ : Region) = _
    rw [h.sp]
    rfl
  rw [← dst] at dest
  rw [← stackEq] at stk
  exact fun hit => hit.elim stk dest

theorem restore (h : Ready l top base i s) {u : State}
    (path : LinkedExecution (imageAt base) h.invoke.cpu log u) (res : Result h.invoke u) :
    ∃ t, Run h log t := by
  obtain ⟨t,full,seen,frame⟩ := restore_linked_path (scope := scope base s) path s rfl
  have abi := res.abi
  have pc := res.returns
  have live := res.running
  have value := res.bytes
  change (readWords u.mem (outputRegion (clip base s)).base).bytes.toList =
    reference (readWords (clip base s).mem (inputRegion (clip base s)).base).bytes at value
  rw [seen] at abi pc live
  rw [seen,h.output,h.input] at value
  simp only [clip,view_mem,readWords,restricted_read64] at value
  exact ⟨t,full,live,⟨abi.nonvolatile,abi.stack,abi.vectors,abi.fpsr,abi.threadPointer⟩,pc,frame,value⟩

theorem pair (a : Ready l top base i s) (b : Ready l top base i t)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v log, List.length log ≤ 520 ∧ Run a log u ∧ Run b log v := by
  have same : SamePublic a.invoke b.invoke :=
    ⟨a.sp.trans b.sp.symm,a.first.trans b.first.symm,a.second.trans b.second.symm,link⟩

  obtain ⟨e,bound,x,y,r,z⟩ := compress_pair a.invoke b.invoke same
  obtain ⟨u,left⟩ := restore a x r
  obtain ⟨v,right⟩ := restore b y z
  exact ⟨u,v,e,bound,left,right⟩

#print axioms Run.advance
#print axioms restore
#print axioms pair

end Crypto.BlsFpToBytes.ARM64.StandardCall.HashCaller
