import Proofs.KzgVerifyBlobKzgProofBatch.ARMParserAccess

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

structure CalcAccess (ctx : Context) (eval : Bool) (s : State) : Prop where
  read : Calculate.Granted eval s
  literal : Calculate.Literal eval (Calculate.middle eval s)
  write : s.mem.canWrite (Calculate.arg2 s) 8 = true
  after : (Calls.program ctx.profile ctx.base).CodeLoaded
    (s.mem.write64 (Calculate.arg2 s) (Calculate.capacity eval))

theorem Active.prepare (d : Active ctx l v entry i s) {eval : Bool}
    (image : Installed ctx s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (Calculate.offset eval)) (live : s.status = .Running)
    (access : CalcAccess ctx eval s) :
    Calculate.Start eval ((l.buffers v).layout v i) ctx.profile ctx.base s := by
  exact ⟨d.calc,d.valid.blob d.lt,image.profile,pos,image.code,live,
    access.read,access.literal,access.write,access.after⟩

structure ChallengeAccess (ctx : Context) (t : State) : Prop extends BranchAccess ctx .parse t where
  args : CalcAccess ctx false (next .parse ctx.base t)
  site : Challenge.ARM64.BlobVerifierSite ctx.image
    (Dispatch.target ctx.profile (Calculate.call false) ctx.base) (Calculate.launch false ctx.profile ctx.base (next .parse ctx.base t))

def Active.hashing (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    {first point args body} (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base (next .commitment ctx.base u) args body t)
    (zero : t.readReg64 .x0 = 0) (g : ChallengeAccess ctx t) :
    Hashing ctx ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt) t := by
  have gate := g.gate (parser.post (d.toSource.parse pointRun.point pointRun.gate pointRun.zero)).1 parser.parser.live
  have parsed := d.parsed pointRun parser
  have after := parsed.gate .parse
  have image : Installed ctx (next .parse ctx.base t) :=
    ⟨g.profile,g.code⟩
  have start := after.prepare image (gate.run zero).2.1 gate.live g.args
  have ready := setup.hashFrame d.valid d.lt
  rw [← d.ptr] at ready
  exact ⟨gate,parsed.parentStack,⟨start,after.stackEq,ready,g.site,after.hashInput start⟩⟩

#print axioms Active.prepare
#print axioms Active.hashing
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validation
