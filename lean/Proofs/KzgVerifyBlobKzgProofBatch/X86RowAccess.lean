import Proofs.KzgVerifyBlobKzgProofBatch.X86DecoderAccess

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

open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)

open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open Calculate (PrefixRun)

structure LastAccess (ctx : Context) (s : Cpu) : Prop extends Installed ctx s where
  point : PointAccess ctx true s

structure RowAccess (ctx : Context) (l : Layout) (proofs : Region)
    (b : Blob) (c : Bytes48) (s : Cpu) where
  key : PointAccess ctx false s
  parse : ∀ {first point u},
    Validate.Stage (l.row.point l.commitments false) ctx.profile ctx.base ctx.adx ctx.auth s first point u →
    u.regs.get .rax = 0 → ParserAccess ctx u
  hash : ∀ {first point u args body t},
    Parse.AfterPoint l.row ctx.profile ctx.base ctx.adx ctx.auth l.commitments s first point u →
    Parse.Stage l.row ctx.profile ctx.base ctx.adx ctx.auth (next .commitment ctx.base u) args body t →
    t.regs.get .rax = 0 → ChallengeAccess ctx t
  eval : ∀ {u t first point args body},
    PrefixRun l ctx.profile ctx.base b c ctx.adx ctx.auth s u t first point args body →
    ∀ (h : Hashing ctx l b c t) {hashed es},
    Challenge.X86_64.BlobRun h.ready.invoke.invoke hashed es →
    EvalAccess ctx hashed
  last : ∀ {u t first point args body hashed es},
    ∀ (front : PrefixRun l ctx.profile ctx.base b c ctx.adx ctx.auth s u t first point args body)
      (h : Hashing ctx l b c t) (run : Challenge.X86_64.BlobRun h.ready.invoke.invoke hashed es)
      (e : Evaluator ctx l hashed) {evaluated log},
    Evaluate.X86_64.BlobRun (e.prepare front h run).eval.invoke.invoke evaluated log →
    LastAccess ctx evaluated

def Reached.sites (past : Reached ctx v (l.buffers v) (Initialize.first entry) i s)
    (h : Setup (Initial.records ctx parent) l v entry)
    (start : Launch (Initial.records ctx parent) l v entry)
    (columns : Columns l v (Initialize.first entry)) (ptr : ctx.stack = (frame entry).child)
    (align : (entry.regs.get .rsp).toNat % 16 = 8) (lt : i < v.blobs.size)
    (g : RowAccess ctx ((l.buffers v).layout v i) (l.buffers v).proofs (v.blobs[i]'lt)
      (start.valid.key lt) (testState s)) :
    Sites ctx ((l.buffers v).layout v i) (l.buffers v).proofs (v.blobs[i]'lt)
      (start.valid.key lt) (start.valid.proof lt) (testState s) := by
  have d := past.active h start columns ptr lt
  refine ⟨start.valid.blob lt,past.keyDecoder h start columns ptr lt g.key,?_,?_,?_,?_⟩
  · intro first point u run zero
    exact d.parserEntry h run zero (g.parse run zero)
  · intro first point u args body t pointRun run zero
    exact d.hashing h pointRun run zero (g.hash pointRun run zero)
  · intro u t first point args body front access hashed es run
    exact d.evaluator h align front access run (g.eval front access run)
  · intro u t first point args body hashed es front access run e evaluated log evaluation
    let last := g.last front access run e evaluation
    have now := d.evaluated (e.prepare front access run) evaluation
    exact now.proofDecoder h last.toInstalled ((e.prepare front access run).eval.output evaluation).1
      evaluation.result.live last.point

#print axioms Reached.sites
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validation
