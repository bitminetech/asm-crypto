import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearTrace
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearCallee
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom request instructionBound)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.G1Lincomb.RISCV64 (Live)
def entry (ctx : Context) (l : Linear) (s : CPU) := launch l ctx.profile ctx.base s
def target (ctx : Context) (l : Linear) := Dispatch.target ctx.profile (call l) ctx.base
def link (ctx : Context) (l : Linear) := Dispatch.link 4 (call l) ctx.base
def front (_ctx : Context) (l : Linear) (s : CPU) : Events :=
  LinearArgs.log l s

structure Start (ctx : Context) (l : Linear) (r : Region) (n : Nat) (s : CPU) : Prop where
  layout : Layout l r n s
  pc : s.pc = ctx.base + BitVec.ofNat 64 (offset l)
  profile : ctx.profile ∈ riscvShaCalls
  code : Placed.Installed ctx.profile ctx.base s
  grant : Crypto.Poly1305.RISCV64.CodeGrants (Calls.bytes ctx.profile) ctx.base s
  read : Crypto.AES128CTR.RISCV64.DataGrants ((ops l).map Crypto.AES128CTR.RISCV64.Op.core) s

variable {ctx : Context} {l : Linear} {r : Region} {n cap : Nat} {s t : CPU}

theorem Start.enter (h : Start ctx l r n s) :
    let t := entry ctx l s
    PointArgs.Path ctx.profile ctx.base s (front ctx l s) t ∧ t.pc = target ctx l ∧
    t.reg 1 = link ctx l ∧ t.reg 2 = s.reg 2 ∧
    request t n (37160 + 32*n) = l.request r n ∧ Live t ∧
    ∀ q, r.Contains q → t.mem.cells q = (Weights.fill r n s.mem).cells q := by
  obtain ⟨path,pos,ret,sp,m⟩ := LinearArgs.run l ctx.base s h.profile h.pc h.code h.grant h.read
  refine ⟨path,pos,ret,sp,h.layout.launch_args _ _,trivial,?_⟩
  intro q _
  exact congrArg (fun data : Arm64.Memory => data.cells q) (m.trans h.layout.fill_eq)

theorem Start.prepare (h : Start ctx l r n s) (ready : Ready r cap n) :
    Header r n (entry ctx l s).mem ∧ Frame l r n s.mem (entry ctx l s).mem :=
  Weights.prepare l ready h.enter.2.2.2.2.2.2

theorem Start.trace (h : Start ctx l r n s) (g : Start ctx l r n t)
    (stack : s.reg 2 = t.reg 2) : front ctx l s = front ctx l t :=
  LinearArgs.same_trace l s t
    (h.pc.trans g.pc.symm) stack (h.layout.msm.trans g.layout.msm.symm)

theorem front_length (ctx : Context) (l : Linear) (s : CPU) :
    (front ctx l s).length = 20 := by rfl

#print axioms Start.enter
#print axioms Start.prepare
#print axioms Start.trace
#print axioms front_length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
