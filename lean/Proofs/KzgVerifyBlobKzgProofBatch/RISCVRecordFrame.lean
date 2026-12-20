import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordMovement

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

variable {row : RowLog} {trace : Trace}

theorem testMovement (_g : Loops.Guard .transcript ctx.profile ctx.base i v.blobs.size s) :
    Movement ctx l v entry s (tested s) := by
  rw [tested,Loops.branch]
  refine ⟨?_,?_,Caller.Progress.refl _ _ _ _ _ _ _⟩
  · constructor <;> simp (config := {decide := true}) [CPU.reg,CPU.put]
  · simp (config := {decide := true}) [CPU.reg,CPU.put]

theorem cursorMovement (_h : Cursor.Exit ctx.profile ctx.base (l.scratch v) v.blobs.size i s)
    (space : Caller.Space l v (frame entry)) (stack : s.reg 2 = (frame entry).body)
    :
    Movement ctx l v entry s (Cursor.next s) := by
  rw [Cursor.next,Loops.advance]
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [Loops.advanced,CPU.reg,CPU.put]
  · simp (config := {decide := true}) [Loops.advanced,CPU.reg,CPU.put]
  · change Caller.Progress _ _ _ _ _ _ _ (s.mem.write64 (s.reg 2 + 40#64) (s.reg 17 + 1))
    rw [stack]
    exact space.store (Initialize.split space.room) (off := 40) (by decide) (by decide) _

theorem Body.movement {cs ps : Region} {c p : EthLib.Cryptography.Kzg.Bytes48}
    (h : Body ctx b cs ps c p s time row f)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (work : b.scratch = l.scratch v) (stack : s.reg 2 = (frame entry).body) : Movement ctx l v entry s f := by
  obtain ⟨t,u,w,key,point,value,_,proof⟩ := h.path
  have a := key.movement space held work
  have c := point.movement space held work (a.stable.trans stack)
  have d := value.movement space held work (c.stable.trans (a.stable.trans stack))
  exact ((a.trans c).trans d).trans (proof.movement space held work)

theorem Turn.movement (h : Turn ctx (l.buffers v) v i time s row u)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (stack : s.reg 2 = (frame entry).body) : Movement ctx l v entry s (Cursor.next u) := by
  have a : Movement ctx l v entry s (tested s) := testMovement h.guard
  have b := h.body.movement space held rfl (a.stable.trans stack)
  exact (a.trans b).trans (cursorMovement h.exit space (b.stable.trans (a.stable.trans stack)))

theorem Run.movement (h : Run ctx (l.buffers v) v i time s trace f)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (stack : s.reg 2 = (frame entry).body) : Movement ctx l v entry s f := by
  induction h with
  | stop _ guard => exact testMovement guard
  | more turn _ ih =>
    have a := turn.movement space held stack
    exact a.trans (ih (a.stable.trans stack))

#print axioms testMovement
#print axioms cursorMovement
#print axioms Body.movement
#print axioms Turn.movement
#print axioms Run.movement
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
