import Proofs.KzgVerifyBlobKzgProofBatch.X86PointStage

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
open X86
open Crypto.Baseline (Region Authority)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)


open Crypto.Kzg.BlobToPoly.X86_64 (inputVector BlobVerifierSite SerialResult outputs inputs outputArea)
open Crypto.Kzg.BlobToPoly (writtenPrefix)
open EthLib.Cryptography.Kzg (Blob)

variable {r : BlobRow} {p : Placement} {base : BitVec 64}
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (Ready)
open Crypto.ChaCha20.X86_64 (execute)
open PointArgs (sp)

variable {s t : Cpu} {auth right : Authority} {adx : Bool}


open EthLib.Cryptography.Kzg (Bytes48)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)

structure Stage (r : BlobRow) (p : Placement) (base : BitVec 64) (adx : Bool) (auth : Authority) (s : Cpu)
    (args body : List (Crypto.X86_64.Event)) (u : Cpu) : Prop where
  start : Start r p base adx auth s
  valid : r.Valid
  site : BlobVerifierSite (target base) (launch p base s) auth
  away : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.scratch
  events : args = fullLog p s
  prepare : LinkedReplay (Block.family (Calls.bytes adx p) base) auth s args (launch p base s)
  parser : SerialResult (start.enter.2.1.invoke valid site) u body

variable {u : Cpu}

theorem Stage.post {args body} {b : Blob} (h : Stage r p base adx auth s args body u)
    (data : inputVector (n := 4096) s.mem r.source.base = b) :
    u.rip = base + 279#64 ∧
    r.Parsed b (Crypto.X86_64.byteView u.mem) (u.regs.get .rax) ∧ Limited r r.poly (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  obtain ⟨atPC,parsed⟩ := h.start.answer h.valid h.site h.parser
  rw [data] at parsed
  exact ⟨atPC,parsed,h.start.writes h.valid h.site h.parser h.away⟩

theorem Stage.pair (h : Start r p base adx auth s) (g : Start r p base adx right t) (v : r.Valid)
    (site : BlobVerifierSite (target base) (launch p base s) auth)
    (other : BlobVerifierSite (target base) (launch p base t) right)
    (ls : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.scratch)
    (lt : (⟨sp t - 8#64,8⟩ : Region).Disjoint r.scratch)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (data : inputVector (n := 4096) s.mem r.source.base = inputVector (n := 4096) t.mem r.source.base) :
    ∃ args body u w, Stage r p base adx auth s args body u ∧ Stage r p base adx right t args body w := by
  obtain ⟨args,body,u,w,events,first,second,left,otherRun⟩ := h.pair g v site other stack data
  exact ⟨args,body,u,w,⟨h,v,site,ls,events,first,left⟩,⟨g,v,other,lt,events.trans (h.trace g stack),second,otherRun⟩⟩

structure AfterPoint (r : BlobRow) (p : Placement) (base : BitVec 64) (adx : Bool) (auth : Authority) (keys : Region)
    (s : Cpu) (args : List (Crypto.X86_64.Event)) (body : List (Crypto.X86_64.Event)) (u : Cpu) : Prop where
  point : Validate.Stage (r.point keys false) p base adx auth s args body u
  gate : Reject.Gate .commitment p base adx auth u
  zero : u.regs.get .rax = 0

theorem AfterPoint.decode {keys : Region} {args body} {c : Bytes48}
    (h : AfterPoint r p base adx auth keys s args body u)
    (data : (r.point keys false).read (Crypto.X86_64.byteView s.mem) = c) :
    let t := Reject.next .commitment base u
    PointResult c (Column.cg.cell r.scratch r.count r.index).base (Crypto.X86_64.byteView t.mem) 0 ∧
    Limited r (Column.cg.cell r.scratch r.count r.index) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) := by
  have result := h.point.column data
  rw [h.zero] at result
  dsimp only
  rw [(h.gate.run h.zero).2.2]
  exact result

#print axioms Stage.post
#print axioms Stage.pair
#print axioms AfterPoint.decode
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
