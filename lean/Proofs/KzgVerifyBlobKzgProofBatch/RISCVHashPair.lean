import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHashCall
import Proofs.KzgVerifyBlobKzgProof.RISCVHashBack

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4300000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.Challenge.RISCV64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout Ready Data reads writes Buffers)

open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Stages (hash_scalar)

structure Site (image : Challenge.RISCV64.Image) (base : BitVec 64) (l : Layout) (k : BitVec 64)
    (b : Blob) (c : Bytes48) (s : CPU) : Prop where
  args : Args l k s
  ready : Ready l k 592
  grants : BlobVerifierSite image base s
  pc : s.pc = base
  header : s.mem.read64 l.row.temp.base = 131240#64
  data : Data l b c s.mem

variable {image : Challenge.RISCV64.Image} {base k : BitVec 64} {l : Layout}
  {b cBlob : Blob} {c other : Bytes48} {s t u : CPU}

noncomputable def Site.invoke (h : Site image base l k b c s) : FullInvocation image base :=
  h.args.invoke h.grants h.ready h.pc  h.header h.data (fun _ => rfl)

theorem Site.pair (h : Site image base l k b c s) (g : Site image base l k cBlob other t)
    (link : s.reg 1#5 = t.reg 1#5) :
    ∃ x y events, BlobRun h.invoke x events ∧ BlobRun g.invoke y events := by
  have stk := h.args.stack.trans g.args.stack.symm
  have output := h.args.output.trans g.args.output.symm
  have blob := h.args.blob.trans g.args.blob.symm
  have key := h.args.key.trans g.args.key.symm
  have temp := h.args.temp.trans g.args.temp.symm
  have eq : SamePublic h.invoke g.invoke :=
    ⟨h.pc.trans g.pc.symm,link,stk,output,blob,key,temp⟩
  obtain ⟨x,left,r⟩ := h.invoke.blob_run
  obtain ⟨y,right,f⟩ := g.invoke.blob_run
  have same := trace_public eq r.trace f.trace
  subst right
  exact ⟨x,y,left,r,f⟩

theorem Site.value (h : Site image base l k b c s) {events} (run : BlobRun h.invoke u events) :
    u.pc = s.reg 1#5 ∧ u.reg 10 = 0 ∧
    readBytes u.mem l.row.z.base 32 = Challenge.referenceBytes b c := by
  refine ⟨run.result.pc,run.result.success,?_⟩
  rw [← hash_scalar u,← h.args.output]
  exact run.result.value

#print axioms Site.pair
#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash
