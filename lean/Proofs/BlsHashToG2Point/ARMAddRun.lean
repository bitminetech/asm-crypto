import Proofs.BlsHashToG2Point.ARMAddSetup
import Proofs.BlsG2Add.ARMEqual
import Proofs.BlsG2Mul.ARMChildren
import Proofs.BlsG2Add.ARMCallTrace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.AddCall

open Crypto.BlsG2Add.ARM64
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.Baseline

open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI)
open Crypto.BlsG2Mul.ARM64 (point_view read_view)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

theorem full_abi {base : Word} {c : Invocation base} {t : Arm64.State} {events : List InstructionObservation}
    (facts : ReturnFacts c.cpu t) (r : CallRoute c t events) : ModeledCPUABI c.cpu t := by
  have kept := call_platform r
  refine ⟨?_, facts.stack, kept.vectors, kept.fpsr, kept.threadPointer⟩
  funext i
  change t.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
    c.cpu.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
  fin_cases i <;> first
    | exact facts.saved 0
    | exact facts.saved 1
    | exact facts.saved 2
    | exact facts.saved 3
    | exact facts.saved 4
    | exact facts.saved 5
    | exact facts.saved 6
    | exact facts.saved 7
    | exact facts.saved 8
    | exact facts.saved 9
    | exact facts.saved 10
    | exact facts.saved 11
    | apply kept.regs; decide


variable {l : Layout} {base : BitVec 64} {s t : Arm64.State}

structure Run (h : Setup l base s) (log : List InstructionObservation) (t : Arm64.State) : Prop where
  path : LinkedExecution base s log t
  route : ∃ small, CallRoute (clipped (invoke h)) small log
  caller : ReturnFacts s t
  abi : ModeledCPUABI s t
  frame : ∀ p, ¬(scopeAt base s).exclusive p → t.mem.cells p = s.mem.cells p
  result : l.added s.mem t.mem

theorem run (h : Setup l base s) : ∃ t e, Run h e t := by
  let sc := scopeAt base s
  let child := clipped (invoke h)
  obtain ⟨a,e,path,route,val⟩ := native_call child (by have := h.alignedBase; omega)
  obtain ⟨t,full,seen,frame⟩ := restore_linked_path (scope := sc) path s (by rfl)
  have abi := full_abi val.caller route
  rw [seen] at abi
  have call := val.caller
  have eq := val.value
  rw [seen] at call eq
  refine ⟨t,e,full,⟨a,route⟩,⟨call.returns,call.stack,call.live,call.saved⟩,⟨abi.nonvolatile,abi.stack,abi.vectors,abi.fpsr,abi.threadPointer⟩,frame,?_⟩
  change pointValue (restrictMem sc t.mem) (s.readReg64 .x2) =
    BlsG2Add.reference (readPoint (restrictMem sc s.mem) (s.readReg64 .x0))
      (readPoint (restrictMem sc s.mem) (s.readReg64 .x1)) at eq
  simp only [point_view,read_view,h.dst,h.first,h.second] at eq
  exact eq

theorem pair (a : Setup l base s) (b : Setup l base t)
    (sp : s.sp = t.sp)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v e, e.length = stepsBound ∧ Run a e u ∧ Run b e v := by
  obtain ⟨u,e,p⟩ := run a
  obtain ⟨v,f,q⟩ := run b
  obtain ⟨_,r⟩ := p.route
  obtain ⟨_,w⟩ := q.route
  have eq := call_events (clipped (invoke a)) (clipped (invoke b))
    ⟨a.first.trans b.first.symm,a.second.trans b.second.symm,a.dst.trans b.dst.symm,sp,link⟩ r w
  subst f
  exact ⟨u,v,e,call_count r,p,q⟩

#print axioms full_abi
#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.ARM64.AddCall
