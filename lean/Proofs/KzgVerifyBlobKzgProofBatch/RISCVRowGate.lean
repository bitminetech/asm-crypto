import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTurnExit
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReturnWords

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : CPU}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}

open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.RISCV64 (Access)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

structure Installed (ctx : Context) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  code : Placed.Installed ctx.profile ctx.base s
  entry : CodeGrants (Calls.bytes ctx.profile) ctx.base s

structure BranchAccess (ctx : Context) (check : Check) (s : CPU) : Prop extends Installed ctx s

structure RejectAccess (ctx : Context) (check : Check) (s : CPU) : Prop
    extends BranchAccess ctx check s where
  grants : DataGrants ((Reject.exitOps check).map Reject.lower) (execute (Reject.test check) s)

theorem BranchAccess.gate (a : BranchAccess ctx check s)
    (pc : s.pc = ctx.base + BitVec.ofNat 64 (rvFailure check).pc) :
    Gate check ctx.profile ctx.base s :=
  ⟨a.profile,pc,a.code,a.entry⟩

theorem Turn.resume (turn : Turn ctx v (l.buffers v) i s row u .proof)
    (d : Active ctx l v entry i (testState s)) (zero : u.reg 10 = 0)
    (a : BranchAccess ctx .proof u) :
    Resume ctx v i u := by
  obtain ⟨atEnd,pos⟩ := turn.exit d
  have gate := a.gate pos
  have after := atEnd.gate .proof
  have pc := (gate.run zero).2.1
  exact ⟨gate,⟨a.profile,pc,after.indices.1,after.indices.2,⟨a.code.bytes,a.code.readOnly⟩,
    ⟨a.entry.align,a.entry.executable⟩,⟨(fun h => nomatch h),(fun h => nomatch h)⟩⟩⟩

theorem Turn.exitReady (turn : Turn ctx v (l.buffers v) i s row u check)
    (d : Active ctx l v entry i (testState s)) (a : RejectAccess ctx check u) :
    Exit check ctx.profile ctx.base u := by
  obtain ⟨_,pc⟩ := turn.exit d
  exact ⟨a.gate pc,a.grants⟩

#print axioms BranchAccess.gate
#print axioms Turn.resume
#print axioms Turn.exitReady
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
