import Proofs.BlsHashToG2Point.RISCVSwuSetup
import Proofs.BlsSimpleSwu.RISCVResult
import Proofs.BlsAggregate.RISCVRestoreWalk

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.MapCall

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsSimpleSwu.RISCV64
open Crypto.BlsG2Uncompress.RISCV64 (Walk OwnedEvents)
open Crypto.BlsAggregate.RISCV64 (restore_walk)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)

variable {l : Layout} {k : Fin 2} {base : Addr} {s t : CPU}

structure Run (h : Setup l k base s) (log : List (List Access)) (t : CPU) : Prop where
  path : Walk s log t
  abi : Result (invoke h) t
  frame : ∀ p, ¬(scope s).exclusive p → t.mem.cells p = s.mem.cells p
  rights : OwnedEvents (scope s) log
  result : l.swu k s.mem t.mem (t.reg 10#5)

theorem restore (h : Setup l k base s) {log : List (List Access)} {a : CPU}
    (path : Path (clipped (invoke h)).cpu (clipped (invoke h)).cpu log a)
    (result : SerialResult (clipped (invoke h)) a) : ∃ out, Run h log out := by
  have walk := path.walked (clipped (invoke h))
  have owned := walk.borrowed (restricted_scope (scope s) s.mem)
  obtain ⟨out,full,seen,frame⟩ := restore_walk walk (sc := scope s) (full := s) rfl
  have abi := transport (invoke h) result path.fixed seen (.refl _ _) frame
  have param : BlsSimpleSwu.RISCV64.parameter (invoke h).cpu =
      (BlsFp6Neg.readFp2 s.mem (l.addr (.u k))).values := h.value.trans h.data.symm
  refine ⟨out,full,abi,frame,owned,⟨?_,?_⟩,h.room.frame _ ?_⟩
  · rw [abi.status,param]
  · intro x hit
    have got := abi.resultPoint x (by rw [param]; exact hit)
    change readPoint out.mem (output s).base = x at got
    rw [h.dst] at got
    exact got
  · intro p stk dst
    apply frame
    change ¬ ((output s).Contains p ∨ (BlsSimpleSwu.RISCV64.frame s).Contains p)
    rw [h.dst]
    exact fun x => x.elim dst stk

theorem pair (a : Setup l k base s) (b : Setup l k base t)
    (sp : s.reg 2 = t.reg 2) (link : s.reg 1 = t.reg 1) :
    ∃ u v log, log.length ≤ pairedBound ∧ Run a log u ∧ Run b log v := by
  have eq : SamePublic (invoke a).cpu (invoke b).cpu :=
    ⟨a.pc.trans b.pc.symm,sp,congrArg Crypto.Baseline.Region.base (a.src.trans b.src.symm),
      congrArg Crypto.Baseline.Region.base (a.dst.trans b.dst.symm),link,a.value.trans b.value.symm⟩
  obtain ⟨e,_,_,size,p,q,x,y⟩ := paired_serial (clipped (invoke a)) (clipped (invoke b)) eq.project
  obtain ⟨u,r⟩ := restore a p x
  obtain ⟨v,w⟩ := restore b q y
  exact ⟨u,v,e,size,r,w⟩

#print axioms restore
#print axioms pair

end Crypto.BlsHashToG2Point.RISCV64.MapCall
