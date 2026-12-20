import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearTrace
import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearCallee
import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom request instructionBound)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.G1Lincomb.X86_64 (Live)
def entry (ctx : Context) (l : Linear) (s : Cpu) := launch l ctx.profile ctx.base s
def target (ctx : Context) (l : Linear) := Dispatch.target ctx.profile (call l) ctx.base
def link (ctx : Context) (l : Linear) := Dispatch.link 5 (call l) ctx.base
def front (ctx : Context) (l : Linear) (s : Cpu) : Events :=
  LinearArgs.fullLog l ctx.profile s

structure Start (ctx : Context) (l : Linear) (r : Region) (n : Nat) (s : Cpu) : Prop where
  layout : Layout l r n s
  pc : s.rip = ctx.base + BitVec.ofNat 64 (offset l)
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  image : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  text : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  live : s.ms = none
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (ops l)
  can : X86.canonical (target ctx l) = true
  push : Crypto.HMACSHA256.X86_64.PermittedAccesses ctx.auth
    (Crypto.ChaCha20.X86_64.execute (ops l) s) (Calls.call ctx.profile (call l)) (Calls.callPush s)
  safe : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Valid
  free : (⟨PointArgs.sp s - 8#64,8⟩ : Region).Disjoint r

variable {ctx : Context} {l : Linear} {r : Region} {n cap : Nat} {s t : Cpu}

theorem Start.enter (h : Start ctx l r n s) :
    let t := entry ctx l s
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (front ctx l s) t ∧ t.rip = target ctx l ∧
    t.mem.readSize .q (PointArgs.sp t) = link ctx l ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    request t n (37160 + 32*n) = l.request r n ∧ Live t ∧
    ∀ q, r.Contains q → (byteView t.mem).cells q = (Weights.fill r n (byteView s.mem)).cells q := by
  obtain ⟨path,pos,sp,m,live⟩ := LinearArgs.run l ctx.adx ctx.base s ctx.auth h.profile h.pc
    h.image h.text h.live h.ready h.can h.push
  refine ⟨path,pos,?_,sp,h.layout.launch_args _ _ h.live,live,?_⟩
  · unfold entry
    rw [m,sp,Crypto.X86_64.read64_write64];rfl
  · intro q hit
    unfold entry
    rw [m,Crypto.X86_64.byteView_write64,← h.layout.fill_eq]
    exact BlsPairingCheck.outside_store _ _ h.safe q (fun bad => h.free q ⟨bad,hit⟩)

theorem Start.prepare (h : Start ctx l r n s) (ready : Ready r cap n) :
    Header r n (byteView (entry ctx l s).mem) ∧ Frame l r n (byteView s.mem) (byteView (entry ctx l s).mem) :=
  Weights.prepare l ready h.enter.2.2.2.2.2.2

theorem Start.trace (h : Start ctx l r n s) (g : Start ctx l r n t)
    (stack : PointArgs.sp s = PointArgs.sp t) : front ctx l s = front ctx l t :=
  LinearArgs.same_trace l ctx.profile s t h.live g.live
    (h.pc.trans g.pc.symm) stack (h.layout.msm.trans g.layout.msm.symm)

theorem front_length (ctx : Context) (l : Linear) (s : Cpu) :
    (front ctx l s).length = 16 := by rfl

#print axioms Start.enter
#print axioms Start.prepare
#print axioms Start.trace
#print axioms front_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearStage
