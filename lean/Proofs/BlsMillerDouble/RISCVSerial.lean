import Proofs.BlsMillerDouble.RISCVRecord
import Proofs.BlsMillerDouble.RISCVFrame
import Proofs.BlsMillerDouble.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 640000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.BlsMiller (Inputs)
open Crypto.BlsMiller.RISCV64 (Path Context)
open Crypto.BlsG2Double (pointValue)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Add.RISCV64 (execute_keeps_reg)

structure Transcript (s : CPU) (es : Trace) : Prop where
  phases : ∃ (before : CPU) (middle : Trace),
    Record s (locations s) 816 (execute capture s) (infinity (locations s) s.mem) middle ∧
    before.pc = s.pc + 512#64 ∧ before.reg 2 = (locations s).work ∧
    es = observations captureOps s ++ middle ++ observations releaseOps before

structure Outcome (s out : CPU) : Prop where
  status : out.reg 10 = 0
  link : out.pc = s.reg 1
  stack : out.reg 2 = s.reg 2
  preserved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4
  line : pointValue out.mem (locations s).line = (result (locations s) s.mem).line
  point : pointValue out.mem (locations s).t = (result (locations s) s.mem).point

private theorem kept (s : CPU) (i : Fin 13) (ok : i.val = 1 ∨ 6 ≤ i.val) :
    (execute capture s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  apply execute_keeps_reg
  have check : ∀ j : Fin 13, j.val = 1 ∨ 6 ≤ j.val →
      captureOps.all (fun op => op.registerTarget != some (frameSlot j.val).register) = true :=
    by decide +kernel
  exact check i ok

theorem serial {s : CPU} (ctx : Context false s (locations s) 816 s)
    (inputs : Inputs (locations s) s.mem) (link : (s.reg 1).toNat % 2 = 0) :
    ∃ out es, Path false s s es out ∧ Outcome s out ∧ Transcript s es := by
  have cap := capture_effect s
  have start := capture_path ctx
  have ext := ctx.bounds.space.toExtents
  have orig := cap.original ext
  have entry : Ready s (locations s) 816 (execute capture s) 32 :=
    ⟨ctx.advance start,cap.pointers,cap.pc⟩
  obtain ⟨middle,before,run⟩ := body entry (orig.inputs inputs)
  have first := start.append run.path
  have last := release_path (ctx.advance first) run.sp run.pc
  have returned := return_effect s before run.sp link
    (saved_words ext cap (run.saved entry (partition s)))
    (fun i hi => (run.retained i (by omega)).trans (kept s i hi))
  have resultEq := run.outputs entry (orig.inputs inputs)
  rw [orig.double] at resultEq
  have record := run.record
  rw [orig.infinity] at record
  refine ⟨execute release before,_,first.append last,
    ⟨returned.status,returned.link,returned.stack,returned.preserved,⟨?_,?_⟩,?_,?_⟩,
    ⟨before,middle,record,run.pc,run.sp,rfl⟩⟩
  · exact (execute_keeps_reg before release 3 (by decide +kernel)).trans
      (run.platform.1.trans (execute_keeps_reg s capture 3 (by decide +kernel)))
  · exact (execute_keeps_reg before release 4 (by decide +kernel)).trans
      (run.platform.2.trans (execute_keeps_reg s capture 4 (by decide +kernel)))
  · rw [returned.memory]
    exact resultEq.1
  · rw [returned.memory]
    exact resultEq.2

def traceBound (s : CPU) : Nat :=
  captureOps.length + bodyCount (infinity (locations s) s.mem) + releaseOps.length

theorem Transcript.count {s : CPU} {es : Trace} (t : Transcript s es) : es.length = traceBound s := by
  obtain ⟨_,_,record,_,_,rfl⟩ := t.phases
  rw [List.length_append,List.length_append,observations_length,record.count,observations_length,traceBound]

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  sp : s.reg 2 = t.reg 2
  layout : locations s = locations t
  route : infinity (locations s) s.mem = infinity (locations t) t.mem

theorem Transcript.public {s t : CPU} {es fs : Trace} (a : Transcript s es)
    (b : Transcript t fs) (h : SamePublic s t) : es = fs := by
  obtain ⟨_,_,left,x,p,rfl⟩ := a.phases
  obtain ⟨_,_,right,y,q,rfl⟩ := b.phases
  rw [h.route,h.layout] at left
  exact congrArg₂ List.append
    (congrArg₂ List.append (capture_public h.pc h.sp) (left.public h.pc right))
    (release_public (by rw [x,y,h.pc]) (by rw [p,q,h.layout]))

#print axioms serial
#print axioms Transcript.count
#print axioms Transcript.public

end Crypto.BlsMillerDouble.RISCV64
