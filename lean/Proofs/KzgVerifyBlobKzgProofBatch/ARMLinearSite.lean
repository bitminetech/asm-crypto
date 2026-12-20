import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearTrace
import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearCallee
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom request instructionBound)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.G1Lincomb.ARM64 (Live)
def entry (ctx : Context) (l : Linear) (s : State) := launch l ctx.profile ctx.base s
def target (ctx : Context) (l : Linear) := Dispatch.target ctx.profile (call l) ctx.base
def link (ctx : Context) (l : Linear) := Dispatch.link 4 (call l) ctx.base
def front (ctx : Context) (l : Linear) (s : State) : Events :=
  LinearArgs.log l ctx.profile ctx.base s

structure Start (ctx : Context) (l : Linear) (r : Region) (n : Nat) (s : State) : Prop where
  layout : Layout l r n s
  pc : s.pc = ctx.base + BitVec.ofNat 64 (offset l)
  profile : ctx.profile ∈ arm64ShaCalls
  image : (Calls.program ctx.profile ctx.base).CodeLoaded s.mem
  live : s.status = .Running
  read : LinearArgs.Read l s
  write : LinearArgs.Store (Crypto.ARM64.Imported.runDecoded (LinearArgs.fetch l) s)
  after : (Calls.program ctx.profile ctx.base).CodeLoaded (written s)

variable {ctx : Context} {l : Linear} {r : Region} {n cap : Nat} {s t : State}

theorem Start.enter (h : Start ctx l r n s) :
    let t := entry ctx l s
    Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s (front ctx l s) t ∧ t.pc = target ctx l ∧
    t.readReg64 .lr = link ctx l ∧ t.sp = s.sp ∧
    request t n (37160 + 32*n) = l.request r n ∧ Live t ∧
    ∀ q, r.Contains q → t.mem.cells q = (Weights.fill r n s.mem).cells q := by
  obtain ⟨path,pos,ret,sp,m,live⟩ := LinearArgs.run l ctx.base s h.profile h.pc
    h.image h.live h.read h.write h.after
  refine ⟨path,pos,ret,sp,h.layout.launch_args _ _ h.read h.write,live,?_⟩
  intro q _
  exact congrArg (fun data : Arm64.Memory => data.cells q) (m.trans h.layout.fill_eq)

theorem Start.prepare (h : Start ctx l r n s) (ready : Ready r cap n) :
    Header r n (entry ctx l s).mem ∧ Frame l r n s.mem (entry ctx l s).mem :=
  Weights.prepare l ready h.enter.2.2.2.2.2.2

theorem Start.trace (h : Start ctx l r n s) (g : Start ctx l r n t)
    (stack : s.sp = t.sp) : front ctx l s = front ctx l t :=
  LinearArgs.same_trace l ctx.profile ctx.base s t h.read h.write g.read g.write
    (h.pc.trans g.pc.symm) stack (h.layout.msm.trans g.layout.msm.symm)

theorem front_length (ctx : Context) (l : Linear) (s : State) :
    (front ctx l s).length = 17 := by rfl

#print axioms Start.enter
#print axioms Start.prepare
#print axioms Start.trace
#print axioms front_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearStage
