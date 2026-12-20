import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearMemory
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVLinearStable

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {trace : Trace} {seg : Segment} {j : Linear} {rom : Rom}

open Weights (phase)

theorem Run.movement (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Movement ctx l v caller s u := by
  have regs := h.stable
  exact ⟨⟨regs.cfg,
    regs.blobs,
    regs.keys,
    regs.proofs,
    regs.scratch,
    regs.out,
    regs.count,
    regs.cg,
    regs.pg,
    regs.zs,
    regs.ys⟩,
    (h.result valid.ready).2.2.2.1,
    ((h.effect d space valid).scheduled ctx.parent).progress space held
      (Initialize.split space.room) (by change 40 ≤ 160;decide)⟩

structure ResetAccess (ctx : Context) (p : Bool) (s : CPU) : Prop extends Records.Installed ctx s where
  data : Crypto.AES128CTR.RISCV64.DataGrants ((reset p).map Crypto.AES128CTR.RISCV64.Op.core) s

structure AccessPlan (ctx : Context) (rom : Rom) (p : Bool) (l : Caller.Layout) (v : Input)
    (a : Batch) (s : CPU) where
  access : StartAccess ctx rom (phase p) l v s
  resume : ∀ {trace u}, Run ctx rom (phase p) (l.scratch v) v.blobs.size a s trace u →
    ResetAccess ctx p u

def AccessPlan.setup (plan : AccessPlan ctx rom p l v a s)
    (d : Records.Current l v caller s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (offset (phase p))) :
    Setup ctx rom p v (l.scratch v) a s := by
  refine ⟨plan.access.site d pos,?_⟩
  intro trace u run
  have g := plan.resume run
  exact ⟨g.profile,g.code,g.entry,g.data⟩

#print axioms Run.movement
#print axioms AccessPlan.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
