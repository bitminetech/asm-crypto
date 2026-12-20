import Proofs.KzgVerifyBlobKzgProofBatch.X86TailState

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail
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
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open LinearStage

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

theorem beginLoop (h : Continue ctx (l.scratch v) true s)
    (d : Records.Current l v caller s) (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Current l v caller (resume true s) ∧ Caller.Progress ctx.parent l v (frame caller) 80 48 (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (resume true s).mem) ∧
    (Loops.index (resume true s)).toNat = 0 ∧ (resume true s).ms = none := by
  have g : Continue ctx (l.scratch v) false s :=
    ⟨h.profile,h.image,h.text,h.live,h.ready,h.valid,h.free⟩
  have m := g.movement d space
  have c := d.advance m space held
  have b := c.tables.positions
  exact ⟨⟨c.stack,b.cfg,b.scratch,b.out,b.count,b.cg,c.tables.columns⟩,m.progress,g.products.2⟩

theorem start {tr : Weighting.Trace} (h : Weighting.Run ctx rom v (l.scratch v) a s tr u)
    (d : Records.Current l v caller s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Position ctx l v caller 0 u ∧ Caller.Progress ctx.parent l v (frame caller) 80 48 (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  have pc := (h.result valid.ready).2.1
  cases h with
  | mk seed first products second =>
    have m := Weighting.beforeSecond seed first products d valid space held
    have c := d.advance m space held
    cases second with
    | mk run next =>
      have b := run.movement c valid space held
      obtain ⟨current,progress,index,live⟩ := beginLoop next (c.advance b space held) space held
      exact ⟨⟨current,pc,index,live⟩,(m.trans b).progress.trans progress⟩

#print axioms beginLoop
#print axioms start
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail
