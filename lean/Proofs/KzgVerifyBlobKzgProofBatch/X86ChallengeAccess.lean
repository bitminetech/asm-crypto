import Proofs.KzgVerifyBlobKzgProofBatch.X86ParserAccess

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Loops (Guard test back testState backState Back)
open Calculate (RowTrace Body)
open Reject (Gate Exit next out)

open Initialize (frame first Launch Setup)
attribute [local irreducible] first
variable {ctx : Context} {v : Input} {w : Buffers} {i : Nat} {s u t : Cpu}
    {row : RowTrace} {check : Check} {a : Batch} {trace : Trace} {k : Option Check}
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context}

open Initialize (Columns Positions)
open Crypto.BlsMillerLoop (Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {parent : Crypto.Baseline.BorrowScope}

open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

structure CalcAccess (ctx : Context) (eval : Bool) (s : Cpu) : Prop where
  ready : Ready ctx.auth s (Calculate.ops eval)
  can : canonical (Dispatch.target ctx.profile (Calculate.call eval) ctx.base) = true
  push : PermittedAccesses ctx.auth (execute (Calculate.ops eval) s)
    (Calls.call ctx.profile (Calculate.call eval)) (Calls.callPush s)

theorem Active.prepare (d : Active ctx l v entry i s) {eval : Bool}
    (image : Installed ctx s)
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (Calculate.offset eval)) (live : s.ms = none)
    (access : CalcAccess ctx eval s) :
    Calculate.Start eval ((l.buffers v).layout v i) ctx.profile ctx.base ctx.adx ctx.auth s := by
  refine ⟨d.calc,d.valid.blob d.lt,image.profile,pos,image.code,image.entry,live,
    access.ready,access.can,access.push,?_,?_⟩
  · rw [PointArgs.sp,d.stack]
    exact d.space.link
  · rw [PointArgs.sp,d.stack]
    exact d.space.linkScratch

structure ChallengeAccess (ctx : Context) (t : Cpu) extends BranchAccess ctx .parse t where
  args : CalcAccess ctx false (next .parse ctx.base t)
  child : Authority
  direction : (Calculate.launch false ctx.profile ctx.base (next .parse ctx.base t)).flags.df = false
  site : Challenge.X86_64.BlobVerifierSite ctx.image
    (Dispatch.target ctx.profile (Calculate.call false) ctx.base) (Calculate.launch false ctx.profile ctx.base (next .parse ctx.base t)) child

def Active.hashing (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    {first point args body} (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base u) args body t)
    (zero : t.regs.get .rax = 0) (g : ChallengeAccess ctx t) :
    Hashing ctx ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt) t := by
  have gate := g.gate (parser.post (d.toSource.parse pointRun.point pointRun.gate pointRun.zero)).1 parser.parser.live
  have parsed := d.parsed pointRun parser
  have after := parsed.gate .parse
  have image : Installed ctx (next .parse ctx.base t) :=
    ⟨g.profile,g.code,g.entry⟩
  have start := after.prepare image (gate.run zero).2.1 gate.live g.args
  have ready := setup.hashFrame d.valid d.lt
  rw [← d.ptr] at ready
  exact ⟨gate,parsed.parentStack,g.child,⟨start,after.stackEq,ready,g.site,g.direction,after.hashInput start⟩⟩

#print axioms Active.prepare
#print axioms Active.hashing
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
