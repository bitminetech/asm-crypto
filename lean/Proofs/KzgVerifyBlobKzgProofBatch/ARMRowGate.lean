import Proofs.KzgVerifyBlobKzgProofBatch.ARMTurnExit
import Proofs.KzgVerifyBlobKzgProofBatch.ARMReturnWords

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : State}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : State} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

variable {parent : Crypto.Baseline.BorrowScope}

open Crypto.KzgVerifyBlobKzgProofBatch.Image

structure Installed (ctx : Context) (s : State) : Prop where
  profile : ctx.profile ∈ arm64ShaCalls
  code : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem

structure BranchAccess (ctx : Context) (check : Check) (s : State) : Prop extends Installed ctx s

structure RejectAccess (ctx : Context) (check : Check) (s : State) : Prop
    extends BranchAccess ctx check s where
  grants : Reject.Readable s

theorem BranchAccess.gate (a : BranchAccess ctx check s)
    (pc : s.pc = ctx.base + BitVec.ofNat 64 (armFailure check).pc) (live : s.status = .Running) :
    Gate check ctx.profile ctx.base s :=
  ⟨a.profile,pc,a.code,live⟩

theorem Turn.resume (turn : Turn ctx v (l.buffers v) i s row u .proof)
    (d : Active ctx l v entry i (testState s)) (zero : u.readReg64 .x0 = 0)
    (a : BranchAccess ctx .proof u) :
    Resume ctx v i u := by
  obtain ⟨atEnd,pos,live⟩ := turn.exit d
  have gate := a.gate pos live
  have after := atEnd.gate .proof
  have pc := (gate.run zero).2.1
  exact ⟨gate,⟨a.profile,pc,after.indices.1,after.indices.2,a.code,live⟩⟩

theorem Turn.exitReady (turn : Turn ctx v (l.buffers v) i s row u check)
    (d : Active ctx l v entry i (testState s)) (a : RejectAccess ctx check u) :
    Exit check ctx.profile ctx.base u := by
  obtain ⟨_,pc,live⟩ := turn.exit d
  exact ⟨a.gate pc live,a.grants⟩

#print axioms BranchAccess.gate
#print axioms Turn.resume
#print axioms Turn.exitReady
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
