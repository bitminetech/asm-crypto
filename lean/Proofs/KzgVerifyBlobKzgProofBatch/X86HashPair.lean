import Proofs.KzgVerifyBlobKzgProofBatch.X86HashCall
import Proofs.KzgVerifyBlobKzgProof.X86HashBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4300000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Hash
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.Challenge.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout Ready Data reads writes Buffers)

open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages (hash_scalar)

structure Site (image : Challenge.X86_64.Image) (base : BitVec 64) (l : Layout) (k : BitVec 64)
    (b : Blob) (c : Bytes48) (auth : Authority) (s : Cpu) : Prop where
  args : Args l k s
  ready : Ready l k 568
  grants : BlobVerifierSite image base s auth
  pc : s.rip = base
  live : s.ms = none
  df : s.flags.df = false
  header : (Crypto.X86_64.byteView s.mem).read64 l.row.temp.base = 131240#64
  data : Data l b c (Crypto.X86_64.byteView s.mem)

variable {image : Challenge.X86_64.Image} {base k : BitVec 64} {l : Layout}
  {b cBlob : Blob} {c other : Bytes48} {s t u : Cpu} {auth right : Authority}

noncomputable def Site.invoke (h : Site image base l k b c auth s) : FullInvocation image base :=
  h.args.invoke h.grants h.ready h.pc h.live h.df h.header h.data

theorem Site.pair (h : Site image base l k b c auth s) (g : Site image base l k cBlob other right t)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ x y events, BlobRun h.invoke x events ∧ BlobRun g.invoke y events := by
  have stk := h.args.stack.trans g.args.stack.symm
  have output := h.args.output.trans g.args.output.symm
  have blob := h.args.blob.trans g.args.blob.symm
  have key := h.args.key.trans g.args.key.symm
  have temp := h.args.temp.trans g.args.temp.symm
  have eq : SamePublic h.invoke g.invoke :=
    ⟨output,blob,key,temp,stk,link⟩
  obtain ⟨x,left,r⟩ := h.invoke.blob_run
  obtain ⟨y,right,f⟩ := g.invoke.blob_run
  have same := trace_public eq r.trace f.trace
  subst right
  exact ⟨x,y,left,r,f⟩

theorem Site.value (h : Site image base l k b c auth s) {events} (run : BlobRun h.invoke u events) :
    u.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ u.regs.get .rax = 0 ∧
    readBytes (Crypto.X86_64.byteView u.mem) l.row.z.base 32 = Challenge.referenceBytes b c := by
  refine ⟨run.result.returned,run.result.success,?_⟩
  rw [← hash_scalar u,← h.args.output]
  exact run.result.value

#print axioms Site.pair
#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Hash
