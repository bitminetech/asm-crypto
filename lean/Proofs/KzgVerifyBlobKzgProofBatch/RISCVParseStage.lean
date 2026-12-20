import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointStage

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector BlobVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open EthLib.Cryptography.Kzg (Blob)

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.Keccak256 (CodeLoaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)

variable {s t : CPU}


open EthLib.Cryptography.Kzg (Bytes48)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)

structure Stage (r : BlobRow) (p : Placement) (base : BitVec 64) (s : CPU)
    (args body : List (List Crypto.RISCV64.Access)) (u : CPU) : Prop where
  start : Start r p base s
  valid : r.Valid
  site : BlobVerifierSite (target base) (launch p base s)
  events : args = log s
  prepare : PointArgs.Path p base s args (launch p base s)
  parser : SerialResult (start.enter.2.1.invoke valid site) u body

variable {u : CPU}

theorem Stage.post {args body} {b : Blob} (h : Stage r p base s args body u)
    (data : inputVector (n := 4096) s.mem r.source.base = b) :
    u.pc = base + 218#64 ∧
    r.Parsed b u.mem (u.reg 10#5) ∧ Limited r r.poly s.mem u.mem := by
  obtain ⟨atPC,parsed⟩ := h.start.answer h.valid h.site h.parser
  rw [data] at parsed
  exact ⟨atPC,parsed,h.start.writes h.valid h.site h.parser⟩

theorem Stage.pair (h : Start r p base s) (g : Start r p base t) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s))
    (other : BlobVerifierSite (target base) (launch p base t))
    (stack : s.reg 2#5 = t.reg 2#5)
    (data : inputVector (n := 4096) s.mem r.source.base = inputVector (n := 4096) t.mem r.source.base) :
    ∃ args body u w, Stage r p base s args body u ∧ Stage r p base t args body w := by
  obtain ⟨args,body,u,w,events,first,second,left,otherRun⟩ := h.pair g v site other stack data
  exact ⟨args,body,u,w,⟨h,v,site,events,first,left⟩,⟨g,v,other,events.trans (h.trace g),second,otherRun⟩⟩

structure AfterPoint (r : BlobRow) (p : Placement) (base : BitVec 64) (keys : Region)
    (s : CPU) (args : List (List Crypto.RISCV64.Access)) (body : List (KzgValidateG1.RISCV64.Event)) (u : CPU) : Prop where
  point : Validate.Stage (r.point keys false) p base s args body u
  gate : Reject.Gate .commitment p base u
  zero : u.reg 10#5 = 0

theorem AfterPoint.decode {keys : Region} {args body} {c : Bytes48}
    (h : AfterPoint r p base keys s args body u)
    (data : (r.point keys false).read s.mem = c) :
    let t := Reject.next .commitment base u
    PointResult c (Column.cg.cell r.scratch r.count r.index).base t.mem 0 ∧
    Limited r (Column.cg.cell r.scratch r.count r.index) s.mem t.mem := by
  have result := h.point.column data
  rw [h.zero] at result
  dsimp only
  rw [(h.gate.run h.zero).2.2]
  exact result

#print axioms Stage.post
#print axioms Stage.pair
#print axioms AfterPoint.decode
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
