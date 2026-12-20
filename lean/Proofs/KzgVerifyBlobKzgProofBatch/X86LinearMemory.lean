import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearAccess
import Proofs.KzgVerifyBlobKzgProofBatch.CallerLinear

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {trace : Trace} {seg : Segment} {j : Linear} {rom : Rom}

theorem Start.effect (h : Start ctx j (l.scratch v) v.blobs.size s) (d : Records.Current l v caller s)
    (space : Caller.Space l v (frame caller)) (valid : (l.buffers v).Valid v) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (entry ctx j s).mem) := by
  obtain ⟨_,_,_,ram,_⟩ := LinearArgs.run j ctx.adx ctx.base s ctx.auth h.profile h.pc
    h.image h.text h.live h.ready h.can h.push
  rw [entry,ram,byteView_write64,h.layout.fill_eq]
  apply Caller.Effect.trans (space.fillHeader valid)
  rw [PointArgs.sp,d.stack]
  have same := fun q => BlsPairingCheck.outside_store
    (Weights.fill (l.scratch v) v.blobs.size (byteView s.mem)) (Dispatch.link 5 (call j) ctx.base) space.link q
  exact ⟨fun q hq => same q (fun bad => space.linkScratch q ⟨bad,space.valid.header_in q hq⟩),
    fun q _ away _ => same q away⟩

theorem Site.stack (h : Site ctx rom j (l.scratch v) v.blobs.size s) (d : Records.Current l v caller s) :
    h.cpu.regs.get .rsp = (frame caller).child := by
  exact h.state.2.2.1.trans (congrArg (· - 8#64) d.stack)

theorem Run.effect (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller))
    (valid : (l.buffers v).Valid v) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  cases h with
  | mk site inputs path =>
    have e := site.start.effect d space valid
    rw [← site.atCall] at e
    apply e.trans
    apply Caller.confined _ space
    intro q miss
    have no : ¬site.resources.auth.writable q := by
      intro yes
      have hit := site.resources.confined q yes
      rw [site.stack d] at hit
      exact miss hit
    have eq := Crypto.Kzg.G1Lincomb.X86_64.Walk.keeps_unwritable path.path q no
    change u.mem.read q = site.cpu.mem.read q at eq
    simp only [byteView,Arm64.Memory.ofFn,eq]

theorem Run.live (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u) : u.ms = none := by
  cases h with
  | mk site inputs path => exact path.returned.live

#print axioms Run.live

#print axioms Start.effect
#print axioms Site.stack
#print axioms Run.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
