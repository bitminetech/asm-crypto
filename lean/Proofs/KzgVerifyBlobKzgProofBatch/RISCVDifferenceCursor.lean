import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceBody
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLoopPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Loops (Guard Back test back)

def tested (s : CPU) := Crypto.Poly1305.RISCV64.execute (test Loop.differences) s
def guardLog (s : CPU) : Events := Crypto.Poly1305.RISCV64.observations (test Loop.differences) s

def next (s : CPU) := Crypto.Poly1305.RISCV64.execute (back Loop.differences) s
def jumpLog (s : CPU) : Events :=
  Crypto.Poly1305.RISCV64.observations (back Loop.differences) s

structure Exit (ctx : Context) (r : Region) (n i : Nat) (s : CPU) : Prop where
  jump : Back Loop.differences ctx.profile ctx.base i n s
  valid : (⟨s.reg 2 + 40,8⟩ : Region).Valid
  free : (⟨s.reg 2 + 40,8⟩ : Region).Disjoint r

variable {ctx : Context} {s t : CPU} {n i : Nat} {r : Region}

theorem Exit.state (h : Exit ctx r n i s) (lt : i < n) :
    (next s).reg 2 = s.reg 2 ∧
    ∀ q, r.Contains q → (next s).mem.cells q = s.mem.cells q := by
  refine ⟨(h.jump.state lt).2.1,?_⟩
  have kept := (h.jump.frame r h.valid h.free).2
  exact kept

theorem guard_same (h : Guard Loop.differences ctx.profile ctx.base i n s)
    (k : Guard Loop.differences ctx.profile ctx.base i n t) (stack : s.reg 2 = t.reg 2) :
    guardLog s = guardLog t :=
  (Loops.same_trace Loop.differences s t (h.pc.trans k.pc.symm) stack).1

theorem Exit.trace (h : Exit ctx r n i s) (k : Exit ctx r n i t)
    (stack : s.reg 2 = t.reg 2) : jumpLog s = jumpLog t := by
  have same := (Loops.same_trace Loop.differences s t
    (h.jump.pc.trans k.jump.pc.symm) stack).2
  exact same

#print axioms Exit.state
#print axioms guard_same
#print axioms Exit.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DifferenceStage
