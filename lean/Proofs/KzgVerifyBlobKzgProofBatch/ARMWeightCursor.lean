import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.WeightInvariant

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Loops (Guard Back test back)

def loop (p : Bool) : Loop := if p then .products else .powers
def tested (p : Bool) (s : State) := Crypto.ARM64.Imported.runDecoded (test (loop p)) s
def guardLog (p : Bool) (s : State) : Events := Crypto.HMACSHA256.ARM64.decodedEvents (test (loop p)) s

def resume (_p : Bool) (s : State) := s

def next (p : Bool) (s : State) := Crypto.ARM64.Imported.runDecoded (back (loop p)) (resume p s)
def jumpLog (p : Bool) (s : State) : Events :=
  Crypto.HMACSHA256.ARM64.decodedEvents (back (loop p)) (resume p s)

structure Exit (ctx : Context) (_r : Region) (n i : Nat) (p : Bool) (s : State) : Prop where
  jump : Back (loop p) ctx.profile ctx.base i n (resume p s)


variable {ctx : Context} {s t : State} {p : Bool} {n i : Nat} {r : Region}

theorem resume_state (p : Bool) (s : State) :
    (resume p s).sp = s.sp ∧ (resume p s).mem = s.mem := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem Exit.state (h : Exit ctx r n i p s) (lt : i < n) :
    (next p s).sp = s.sp ∧
    ∀ q, r.Contains q → (next p s).mem.cells q = s.mem.cells q := by
  refine ⟨(h.jump.state lt).2.1.trans (resume_state p s).1,?_⟩
  have kept := (h.jump.frame r).2
  rw [(resume_state p s).2] at kept
  exact kept

theorem guard_same (h : Guard (loop p) ctx.profile ctx.base i n s)
    (k : Guard (loop p) ctx.profile ctx.base i n t) (stack : s.sp = t.sp) :
    guardLog p s = guardLog p t :=
  (Loops.same_trace (loop p) s t (h.pc.trans k.pc.symm) stack
    (BitVec.eq_of_toNat_eq (h.row.trans k.row.symm)) (BitVec.eq_of_toNat_eq (h.count.trans k.count.symm))).1

theorem Exit.trace (h : Exit ctx r n i p s) (k : Exit ctx r n i p t)
    (stack : s.sp = t.sp) : jumpLog p s = jumpLog p t := by
  have sp := (resume_state p s).1.trans (stack.trans (resume_state p t).1.symm)
  have same := (Loops.same_trace (loop p) (resume p s) (resume p t)
    (h.jump.pc.trans k.jump.pc.symm) sp
    (BitVec.eq_of_toNat_eq (h.jump.row.trans k.jump.row.symm)) (BitVec.eq_of_toNat_eq (h.jump.count.trans k.jump.count.symm))).2
  exact same

#print axioms resume_state
#print axioms Exit.state
#print axioms guard_same
#print axioms Exit.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
