import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferencePlan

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

def StartAccess.lastSite (g : StartAccess ctx rom .differences l v s)
    (d : Tail.Current l v caller s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (offset .differences)) :
    Site ctx rom .differences (l.scratch v) v.blobs.size s := by
  refine ⟨⟨d.layout,pos,g.profile,g.code,g.entry,g.read⟩,_,rfl,g.resources⟩

theorem Site.lastStack (h : Site ctx rom j (l.scratch v) v.blobs.size s) (d : Tail.Current l v caller s) :
    h.cpu.reg 2 = (frame caller).child := by
  rw [h.state.2.2.1,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem Run.lastEffect (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u)
    (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller))
    (valid : (l.buffers v).Valid v) :
    Caller.Effect l v (frame caller) s.mem u.mem := by
  cases h with
  | mk site inputs path =>
    have e := site.start.effect space valid
    rw [← site.atCall] at e
    apply e.trans
    apply Caller.confined _ space
    intro q miss
    have no : ¬site.resources.rights.exclusive q := by
      intro yes
      have hit := site.resources.confined q yes
      rw [site.lastStack d] at hit
      exact miss hit
    exact path.outside q no

theorem Run.lastMovement (h : Run ctx rom j (l.scratch v) v.blobs.size a s trace u)
    (d : Tail.Current l v caller s) (valid : (l.buffers v).Valid v)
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
    ((h.lastEffect d space valid).scheduled ctx.parent).progress space held
      (Initialize.split space.room) (by change 40 ≤ 160;decide)⟩

#print axioms StartAccess.lastSite
#print axioms Site.lastStack
#print axioms Run.lastEffect
#print axioms Run.lastMovement
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.LinearStage
