import Proofs.BlsHashToG2Point.RISCVAddRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Addition

open Crypto.BlsG2Add.RISCV64
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.Baseline

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsG2Mul.Standard.RISCV64 (point_view read_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)

variable {base : BitVec 64}

structure Run (h : Caller base) (log : List (List Access)) (t : CPU) : Prop where
  path : Path (clip h).cpu h.cpu log t
  route : ∃ small, CallRoute (clip h) small log
  caller : ReturnFacts h.cpu t
  frame : ∀ p, ¬(scopeAt h.cpu).exclusive p → t.mem.cells p = h.cpu.mem.cells p
  result : pointValue t.mem (h.cpu.reg 12#5) =
    BlsG2Add.reference (readPoint h.cpu.mem (h.cpu.reg 10#5)) (readPoint h.cpu.mem (h.cpu.reg 11#5))

theorem run (h : Caller base) : ∃ t e, Run h e t := by
  let sc := scopeAt h.cpu
  let child := clip h
  obtain ⟨a,e,path,route,val⟩ := native_call child
  obtain ⟨t,full,seen,frame⟩ := Path.restore (scope := sc) (actual := h.cpu) path rfl
  have call := val.caller
  have eq := val.value
  rw [seen] at call eq
  refine ⟨t,e,full,⟨a,route⟩,⟨call.pc,call.sp,call.saved⟩,frame,?_⟩
  change pointValue (restrictMem sc t.mem) (h.cpu.reg 12) =
    BlsG2Add.reference (readPoint (restrictMem sc h.cpu.mem) (h.cpu.reg 10))
      (readPoint (restrictMem sc h.cpu.mem) (h.cpu.reg 11)) at eq
  simp only [point_view,read_view] at eq
  exact eq


theorem Run.length {a : Caller base} {t : CPU} {e}
    (p : Run a e t) : e.length = traceBound := by
  obtain ⟨_,r⟩ := p.route
  exact route_count r

theorem Run.public {a b : Caller base} {s t : CPU} {e f}
    (p : Run a e s) (q : Run b f t) (same : SamePublic a.cpu b.cpu) : e = f := by
  obtain ⟨_,r⟩ := p.route
  obtain ⟨_,w⟩ := q.route
  exact call_public (clip a) (clip b) ⟨same.pc,same.sp,same.first,same.second,same.output,same.link⟩ r w

#print axioms run
#print axioms Run.length
#print axioms Run.public

end Crypto.Kzg.VerifyImpl.RISCV64.Addition
