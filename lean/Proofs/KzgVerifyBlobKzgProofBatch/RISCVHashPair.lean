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

open Crypto.BlsFp6Mul.RISCV64 (view restricted_read64 restricted_read8 view_mem)

noncomputable def localCPU (image : Challenge.RISCV64.Image) (base : Addr) (s : CPU) :=
  view (scope image base s) s

/-- The delegated memory view masks the rest of the batch frame and code.
    Placement still covers every fetch, including the halfword suffix. -/
structure Grant (image : Challenge.RISCV64.Image) (base : Addr) (s : CPU) : Prop where
  site : BlobVerifierSite image base (localCPU image base s)
  ram : ∀ r ∈ sharedRegions image base s ++ exclusiveRegions s,
    Crypto.RISCV64.SailPort.RAMWindow r.base r.bytes
  hashExecutable : (localCPU image base s).mem.canExec (hashTarget image base)
    (Crypto.RISCV64.codeEnd + 2) = true
  digestExecutable : ∀ i : Crypto.Kzg.FrFromDigest.RISCV64.Image,
    (localCPU image base s).mem.canExec
      (Crypto.Kzg.FrFromDigest.RISCV64.imageRegion (digestBase image base) i).base
      (Crypto.Kzg.FrFromDigest.RISCV64.imageRegion (digestBase image base) i).bytes = true

structure Site (image : Challenge.RISCV64.Image) (base : BitVec 64) (l : Layout) (k : BitVec 64)
    (b : Blob) (c : Bytes48) (s : CPU) : Prop where
  args : Args l k s
  ready : Ready l k 592
  grants : Grant image base s
  pc : s.pc = base
  header : s.mem.read64 l.row.temp.base = 131240#64
  data : Data l b c s.mem

variable {image : Challenge.RISCV64.Image} {base k : BitVec 64} {l : Layout}
  {b cBlob : Blob} {c other : Bytes48} {s t u : CPU}

noncomputable def Site.invoke (h : Site image base l k b c s) : FullInvocation image base :=
  let args : Args l k (localCPU image base s) :=
    ⟨h.args.stack,h.args.blob,h.args.key,h.args.temp,h.args.output⟩
  args.invoke h.grants.site h.ready h.pc
    (by rw [localCPU,view_mem,restricted_read64];exact h.header) h.data (restricted_read8 _ _)

theorem Site.placement (h : Site image base l k b c s) : h.invoke.Placement :=
  ⟨h.grants.ram,h.grants.hashExecutable,h.grants.digestExecutable⟩

structure Run (h : Site image base l k b c s) (u : CPU) (events : List (List Crypto.RISCV64.Access)) : Prop where
  path : SerialPath s events u
  checked : BlobRun h.invoke (view (scope image base s) u) events
  frame : ∀ p, ¬(scope image base s).exclusive p → u.mem.cells p = s.mem.cells p

theorem Run.result {h : Site image base l k b c s} {events} (run : Run h u events) :
    Challenge.RISCV64.Result h.invoke (view (scope image base s) u) := run.checked.result

theorem Run.bound {h : Site image base l k b c s} {events} (run : Run h u events) :
    events.length ≤ Challenge.RISCV64.stepBound := run.checked.bound

theorem Site.restore (h : Site image base l k b c s) {events} (run : BlobRun h.invoke u events) :
    ∃ t, Run h t events := by
  obtain ⟨y,path,seen,frame⟩ := run.lift h.placement s rfl
  subst u
  exact ⟨y,path,run,frame⟩

#print axioms Site.placement
#print axioms Run.result
#print axioms Run.bound
#print axioms Site.restore

theorem Site.pair (h : Site image base l k b c s) (g : Site image base l k cBlob other t)
    (link : s.reg 1#5 = t.reg 1#5) :
    ∃ x y events, Run h x events ∧ Run g y events := by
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
  obtain ⟨u,one⟩ := h.restore r
  obtain ⟨v,two⟩ := g.restore f
  exact ⟨u,v,left,one,two⟩

theorem Site.value (h : Site image base l k b c s) {events} (run : Run h u events) :
    u.pc = s.reg 1#5 ∧ u.reg 10 = 0 ∧
    readBytes u.mem l.row.z.base 32 = Challenge.referenceBytes b c := by
  refine ⟨run.result.pc,run.result.success,?_⟩
  have value : readBytes (view (scope image base s) u).mem l.row.z.base 32 =
      Challenge.referenceBytes b c := by
    rw [← hash_scalar _,← h.args.output]
    exact run.result.value
  simpa only [readBytes,view_mem,restricted_read8] using value

#print axioms Site.pair
#print axioms Site.value
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Hash
