import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedState

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage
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
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

structure Position (ctx : Context) (l : Caller.Layout) (v : Input) (caller : CPU)
    (p : Bool) (i : Nat) (s : CPU) : Prop extends Records.Current l v caller s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (rvSite (loop p)).offset
  index : (Loops.index (loop p) s).toNat = i
  positive : p = false → 0 < i
  powers : p = false → s.reg 24 = (array (l.scratch v) v.blobs.size false).base

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightStage

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Records (Context Events Movement)
open Initialize (frame)
open Weights (usable cell)
open Crypto.RISCV64 (CPU)
variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s : CPU}

theorem Start.movement (h : Start ctx (l.scratch v) v.blobs.size s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (d : Records.Current l v entry s) (pos : 0 < v.blobs.size) : Movement ctx l v entry s (out s) := by
  obtain ⟨regs,_,m,frameMem,ram⟩ := h.changed valid.ready pos
  refine ⟨regs,(h.effect valid.ready pos).2.1,?_⟩
  have e : Caller.Effect l v (frame entry) s.mem m :=
    space.slot (Nat.zero_le _) (usable valid.ready pos false) (fun q _ _ => frameMem q)
  have first : Caller.Progress ctx.parent l v (frame entry) 40 112 s.mem m :=
    (e.scheduled ctx.parent).progress space held (Initialize.split space.room)
      (by change 40 ≤ 160;decide)
  rw [ram,d.stack]
  exact first.trans (space.store (Initialize.split space.room) (off := 40) (by decide) (by decide) _)

theorem Start.launch (h : Start ctx (l.scratch v) v.blobs.size s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (d : Records.Current l v entry s) (pos : 0 < v.blobs.size) :
    WeightStage.Position ctx l v entry false 1 (out s) := by
  have m := h.movement valid space held d pos
  have current := d.advance m space held
  obtain ⟨pc,_,_⟩ := h.effect valid.ready pos
  obtain ⟨_,ptr,_,_,ram⟩ := h.changed valid.ready pos
  refine ⟨current,pc,?_,by decide,fun _ => ptr.trans h.dest⟩
  change ((out s).mem.read64 ((out s).reg 2 + 40#64)).toNat = 1
  rw [m.stable,ram,StackSlots.same]
  rfl

#print axioms Start.movement
#print axioms Start.launch
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
