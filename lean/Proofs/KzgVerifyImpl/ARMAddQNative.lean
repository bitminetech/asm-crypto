import Proofs.BlsHashToG2Point.ARMAddRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Addition

open Crypto.BlsG2Add.ARM64
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.Baseline

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.BlsG2Mul.ARM64 (point_view read_view)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

open Crypto.BlsHashToG2Point.ARM64.AddCall (full_abi)

variable {base : BitVec 64}

structure Run (h : Resources base) (log : List InstructionObservation) (t : Arm64.State) : Prop where
  path : LinkedExecution base h.cpu log t
  route : ∃ small, CallRoute (clipped h) small log
  caller : ReturnFacts h.cpu t
  abi : ModeledCPUABI h.cpu t
  frame : ∀ p, ¬(scopeAt base h.cpu).exclusive p → t.mem.cells p = h.cpu.mem.cells p
  result : pointValue t.mem (h.cpu.readReg64 .x2) =
    BlsG2Add.reference (readPoint h.cpu.mem (h.cpu.readReg64 .x0)) (readPoint h.cpu.mem (h.cpu.readReg64 .x1))

theorem run (h : Resources base) : ∃ t e, Run h e t := by
  let sc := scopeAt base h.cpu
  let child := clipped h
  obtain ⟨a,e,path,route,val⟩ := native_call child (by have := h.alignedBase; omega)
  obtain ⟨t,full,seen,frame⟩ := restore_linked_path (scope := sc) path h.cpu (by rfl)
  have abi := full_abi val.caller route
  rw [seen] at abi
  have call := val.caller
  have eq := val.value
  rw [seen] at call eq
  refine ⟨t,e,full,⟨a,route⟩,⟨call.returns,call.stack,call.live,call.saved⟩,⟨abi.nonvolatile,abi.stack,abi.vectors,abi.fpsr,abi.threadPointer⟩,frame,?_⟩
  change pointValue (restrictMem sc t.mem) (h.cpu.readReg64 .x2) =
    BlsG2Add.reference (readPoint (restrictMem sc h.cpu.mem) (h.cpu.readReg64 .x0))
      (readPoint (restrictMem sc h.cpu.mem) (h.cpu.readReg64 .x1)) at eq
  simp only [point_view,read_view] at eq
  exact eq


theorem Run.length {a : Resources base} {t : Arm64.State} {e}
    (p : Run a e t) : e.length = stepsBound := by
  obtain ⟨_,r⟩ := p.route
  exact call_count r

theorem Run.public {a b : Resources base} {s t : Arm64.State} {e f}
    (p : Run a e s) (q : Run b f t) (same : SamePublic a.cpu b.cpu) : e = f := by
  obtain ⟨_,r⟩ := p.route
  obtain ⟨_,w⟩ := q.route
  exact call_events (clipped a) (clipped b) ⟨same.first,same.second,same.destination,same.stack,same.link⟩ r w

#print axioms run
#print axioms Run.length
#print axioms Run.public

end Crypto.Kzg.VerifyImpl.ARM64.Addition
