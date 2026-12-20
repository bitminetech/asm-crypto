import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParserAccess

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

structure CalcAccess (ctx : Context) (eval : Bool) (s : CPU) : Prop where
  write : (Access.write (Calculate.arg2 s) .double).permitted s.mem = true

theorem Active.prepare (d : Active ctx l v entry i s) {eval : Bool}
    (image : Installed ctx s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (Calculate.offset eval))
    (access : CalcAccess ctx eval s) :
    Calculate.Start eval ((l.buffers v).layout v i) ctx.profile ctx.base s := by
  exact ⟨d.calc,d.valid.blob d.lt,image.profile,pos,image.code,image.entry,access.write⟩

structure ChallengeAccess (ctx : Context) (t : CPU) : Prop extends BranchAccess ctx .parse t where
  args : CalcAccess ctx false (next .parse ctx.base t)
  site : Challenge.RISCV64.BlobVerifierSite ctx.image
    (Dispatch.target ctx.profile (Calculate.call false) ctx.base) (Calculate.launch false ctx.profile ctx.base (next .parse ctx.base t))

def Active.hashing (d : Active ctx l v entry i s) (setup : Setup env l v entry)
    {first point args body} (pointRun : Parse.AfterPoint ((l.buffers v).layout v i).row ctx.profile ctx.base ((l.buffers v).layout v i).commitments s first point u)
    (parser : Parse.Stage ((l.buffers v).layout v i).row ctx.profile ctx.base (next .commitment ctx.base u) args body t)
    (zero : t.reg 10 = 0) (g : ChallengeAccess ctx t) :
    Hashing ctx ((l.buffers v).layout v i) (v.blobs[i]'d.lt) (d.valid.key d.lt) t := by
  have gate := g.gate (parser.post (d.toSource.parse pointRun.point pointRun.gate pointRun.zero)).1
  have parsed := d.parsed pointRun parser
  have after := parsed.gate .parse
  have image : Installed ctx (next .parse ctx.base t) :=
    ⟨g.profile,⟨g.code.bytes,g.code.readOnly⟩,⟨g.entry.align,g.entry.executable⟩⟩
  have start := after.prepare image (gate.run zero).2.1 g.args
  have ready := setup.hashFrame d.valid d.lt
  rw [← d.ptr] at ready
  exact ⟨gate,parsed.parentStack,⟨start,after.stackEq,ready,g.site,after.hashInput start⟩⟩

#print axioms Active.prepare
#print axioms Active.hashing
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Validation
