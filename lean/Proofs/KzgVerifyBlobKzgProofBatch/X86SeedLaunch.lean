import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedState

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage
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
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

structure Position (ctx : Context) (l : Caller.Layout) (v : Input) (caller : Cpu)
    (p : Bool) (i : Nat) (s : Cpu) : Prop extends Records.Current l v caller s where
  pc : s.rip = ctx.base + BitVec.ofNat 64 (x86Site (loop p)).offset
  index : (Loops.index s).toNat = i
  positive : p = false → 0 < i
  live : s.ms = none

end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightStage

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Records (Context Events Movement)
open Initialize (frame)
open Weights (usable cell)
open X86
open Crypto.X86_64 (byteView byteView_read64)
variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s : Cpu}

theorem Start.movement (h : Start ctx (l.scratch v) v.blobs.size s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (d : Records.Current l v entry s) (pos : 0 < v.blobs.size) : Movement ctx l v entry s (out s) := by
  obtain ⟨regs,m,frameMem,ram⟩ := h.changed valid.ready pos
  refine ⟨regs,(h.effect valid.ready pos).2.1,?_⟩
  have e : Caller.Effect l v (frame entry) (Crypto.X86_64.byteView s.mem) m :=
    space.slot (Nat.zero_le _) (usable valid.ready pos false) (fun q _ _ => frameMem q)
  have first : Caller.Progress ctx.parent l v (frame entry) 80 48 (Crypto.X86_64.byteView s.mem) m :=
    (e.scheduled ctx.parent).progress space held (Initialize.split space.room)
      (by change 80 ≤ 152;decide)
  rw [ram,d.stack]
  exact first.trans (space.store (Initialize.split space.room) (off := 80) (by decide) (by decide) _)

theorem Start.launch (h : Start ctx (l.scratch v) v.blobs.size s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (d : Records.Current l v entry s) (pos : 0 < v.blobs.size) :
    WeightStage.Position ctx l v entry false 1 (out s) := by
  have m := h.movement valid space held d pos
  have current := d.advance m space held
  obtain ⟨pc,_,live,_⟩ := h.effect valid.ready pos
  obtain ⟨_,_,_,ram⟩ := h.changed valid.ready pos
  refine ⟨current,pc,?_,by decide,live⟩
  rw [Loops.index,Loops.addr,byteView_read64,m.stable,ram,show (80 : Val) = 80#64 by rfl,StackSlots.same]
  rfl

#print axioms Start.movement
#print axioms Start.launch
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
