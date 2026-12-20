import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceBody
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Loops (Guard Back test back)

def tested (s : State) := Crypto.ARM64.Imported.runDecoded (test Loop.differences) s
def guardLog (s : State) : Events := Crypto.HMACSHA256.ARM64.decodedEvents (test Loop.differences) s


def next (s : State) := Crypto.ARM64.Imported.runDecoded (back Loop.differences) s
def jumpLog (s : State) : Events :=
  Crypto.HMACSHA256.ARM64.decodedEvents (back Loop.differences) s

structure Exit (ctx : Context) (_r : Region) (n i : Nat) (s : State) : Prop where
  jump : Back Loop.differences ctx.profile ctx.base i n s


variable {ctx : Context} {s t : State} {n i : Nat} {r : Region}

theorem Exit.state (h : Exit ctx r n i s) (lt : i < n) :
    (next s).sp = s.sp ∧
    ∀ q, r.Contains q → (next s).mem.cells q = s.mem.cells q := by
  refine ⟨(h.jump.state lt).2.1,?_⟩
  have kept := (h.jump.frame r).2
  exact kept

theorem guard_same (h : Guard Loop.differences ctx.profile ctx.base i n s)
    (k : Guard Loop.differences ctx.profile ctx.base i n t) (stack : s.sp = t.sp) :
    guardLog s = guardLog t :=
  (Loops.same_trace Loop.differences s t (h.pc.trans k.pc.symm) stack
    (BitVec.eq_of_toNat_eq (h.row.trans k.row.symm)) (BitVec.eq_of_toNat_eq (h.count.trans k.count.symm))).1

theorem Exit.trace (h : Exit ctx r n i s) (k : Exit ctx r n i t)
    (stack : s.sp = t.sp) : jumpLog s = jumpLog t := by
  have same := (Loops.same_trace Loop.differences s t
    (h.jump.pc.trans k.jump.pc.symm) stack
    (BitVec.eq_of_toNat_eq (h.jump.row.trans k.jump.row.symm)) (BitVec.eq_of_toNat_eq (h.jump.count.trans k.jump.count.symm))).2
  exact same

#print axioms Exit.state
#print axioms guard_same
#print axioms Exit.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DifferenceStage
