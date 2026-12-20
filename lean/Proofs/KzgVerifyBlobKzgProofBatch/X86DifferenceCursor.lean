import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceBody
import Proofs.KzgVerifyBlobKzgProofBatch.X86LoopPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Loops (Guard Back test back)

def tested (s : Cpu) := Crypto.ChaCha20.X86_64.execute (test Loop.differences) s
def guardLog (s : Cpu) : Events := Crypto.Kzg.CellChallenge.X86_64.eventsFor (test Loop.differences) s


def next (s : Cpu) := Crypto.ChaCha20.X86_64.execute (back Loop.differences) s
def jumpLog (s : Cpu) : Events :=
  Crypto.Kzg.CellChallenge.X86_64.eventsFor (back Loop.differences) s

structure Exit (ctx : Context) (r : Region) (n i : Nat) (s : Cpu) : Prop where
  jump : Back Loop.differences ctx.profile ctx.base i n ctx.adx ctx.auth s
  valid : (⟨Loops.addr s,8⟩ : Region).Valid
  free : (⟨Loops.addr s,8⟩ : Region).Disjoint r

variable {ctx : Context} {s t : Cpu} {n i : Nat} {r : Region}

theorem Exit.state (h : Exit ctx r n i s) (lt : i < n) :
    PointArgs.sp (next s) = PointArgs.sp s ∧
    ∀ q, r.Contains q → (byteView (next s).mem).cells q = (byteView s.mem).cells q := by
  refine ⟨(h.jump.state lt).2.1,?_⟩
  have kept := (h.jump.frame r h.valid h.free).2
  exact kept

theorem guard_same (h : Guard Loop.differences ctx.profile ctx.base i n ctx.adx ctx.auth s)
    (k : Guard Loop.differences ctx.profile ctx.base i n ctx.adx ctx.auth t) (stack : PointArgs.sp s = PointArgs.sp t) :
    guardLog s = guardLog t :=
  (Loops.public_logs Loop.differences s t h.live k.live (h.pc.trans k.pc.symm) stack).1

theorem Exit.trace (h : Exit ctx r n i s) (k : Exit ctx r n i t)
    (stack : PointArgs.sp s = PointArgs.sp t) : jumpLog s = jumpLog t := by
  have same := (Loops.public_logs Loop.differences s t
    h.jump.live k.jump.live (h.jump.pc.trans k.jump.pc.symm) stack).2
  exact same

#print axioms Exit.state
#print axioms guard_same
#print axioms Exit.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DifferenceStage
