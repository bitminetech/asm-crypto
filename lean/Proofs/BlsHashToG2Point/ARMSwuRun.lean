import Proofs.BlsHashToG2Point.ARMSwuSetup
import Proofs.BlsSimpleSwu.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.MapCall

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation ModeledCPUABI observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Baseline (CallAccess)
open Crypto.BlsFp12Mul.ARM64 (view view_reg restore_linked_path)
open Crypto.BlsSimpleSwu.ARM64

variable {l : Layout} {k : Fin 2} {base : BitVec 64} {s t : State}

structure Run (h : Setup l k base s) (log : List InstructionObservation) (t : State) : Prop where
  path : LinkedExecution (imageAt base) s log t
  abi : ModeledCPUABI s t
  live : t.status = .Running
  pc : t.pc = s.readReg64 .lr
  frame : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p
  rights : ∀ e ∈ log, CallAccess (scope base s) (observedAccessEvent e)
  result : l.swu k s.mem t.mem (t.readReg64 .x0)

theorem restore (h : Setup l k base s) {log : List InstructionObservation} {a : State}
    (path : LinkedExecution (imageAt base) (invoke h).cpu log a)
    (result : SerialResult (invoke h) a) : ∃ out, Run h log out := by
  have access := path.borrowed_accesses (invoke h).permissions
  have abi := serial_abi (invoke h) result (path_platform path)
  obtain ⟨out,run,seen,frame⟩ := restore_linked_path path (scope := scope base s) s rfl
  have pc := result.returned
  have live := result.live
  have status := result.status
  rw [seen] at abi pc live
  rw [seen,view_reg] at status
  have arg : BlsSimpleSwu.ARM64.parameter (invoke h).cpu =
      (BlsFp6Neg.readFp2 s.mem (l.addr (.u k))).values := (invoke_value h).trans h.data.symm
  rw [arg] at status
  refine ⟨out,run,⟨abi.nonvolatile,abi.stack,abi.vectors,abi.fpsr,abi.threadPointer⟩,live,pc,frame,access,⟨status,?_⟩,h.room.frame _ ?_⟩
  · intro x hit
    have got := result.resultPoint x (by rw [arg]; exact hit)
    change readPoint a.mem (output s).base = x at got
    rw [seen,readPoint,pair_view,pair_view,h.dst] at got
    exact got
  · intro p stk dst
    apply frame
    change ¬ ((output s).Contains p ∨ (BlsSimpleSwu.ARM64.frame s).Contains p)
    rw [h.dst]
    exact fun x => x.elim dst stk

theorem pair (a : Setup l k base s) (b : Setup l k base t)
    (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ u v log, log.length ≤ pairedBound ∧ Run a log u ∧ Run b log v := by
  have src : input s = input t := a.src.trans b.src.symm
  have dst : output s = output t := a.dst.trans b.dst.symm
  have eq : SamePublic (invoke a).cpu (invoke b).cpu :=
    ⟨sp,congrArg Crypto.Baseline.Region.base src,congrArg Crypto.Baseline.Region.base dst,
     link,(invoke_value a).trans (invoke_value b).symm⟩
  obtain ⟨_,_,e,size,p,q,x,y⟩ := paired_serial _ _ eq
  obtain ⟨u,r⟩ := restore a p x
  obtain ⟨v,w⟩ := restore b q y
  exact ⟨u,v,e,size,r,w⟩

#print axioms restore
#print axioms pair

end Crypto.BlsHashToG2Point.ARM64.MapCall
