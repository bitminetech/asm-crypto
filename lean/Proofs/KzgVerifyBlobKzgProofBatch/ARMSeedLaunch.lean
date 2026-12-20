import Proofs.KzgVerifyBlobKzgProofBatch.ARMSeedState

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {p : Bool} {trace : Trace} {body : Multiply.Log}

structure Position (ctx : Context) (l : Caller.Layout) (v : Input) (caller : State)
    (p : Bool) (i : Nat) (s : State) : Prop extends Records.Current l v caller s where
  pc : s.pc = ctx.base + BitVec.ofNat 64 (armSite (loop p)).offset
  index : (s.readReg64 .x26).toNat = i
  positive : p = false → 0 < i
  powers : p = false → s.readReg64 .x27 = (array (l.scratch v) v.blobs.size false).base
  live : s.status = .Running

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightStage

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
open Records (Context Events Movement)
open Initialize (frame)
open Weights (usable cell)
open Arm64 (State)
variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s : State}

theorem Start.movement (h : Start ctx (l.scratch v) v.blobs.size s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (pos : 0 < v.blobs.size) : Movement ctx l v entry s (out s) := by
  obtain ⟨regs,_,m,frameMem,ram⟩ := h.changed valid.ready pos
  refine ⟨regs,(h.effect valid.ready pos).2.1,?_⟩
  have e : Caller.Effect l v (frame entry) s.mem m :=
    space.slot (Nat.zero_le _) (usable valid.ready pos false) (fun q _ _ => frameMem q)
  have first : Caller.Progress ctx.parent l v (frame entry) 72 96 s.mem m :=
    (e.scheduled ctx.parent).progress space held (Initialize.split space.room)
      (by change 72 ≤ 176;decide)
  rw [ram]
  exact first

theorem Start.launch (h : Start ctx (l.scratch v) v.blobs.size s) (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (d : Records.Current l v entry s) (pos : 0 < v.blobs.size) :
    WeightStage.Position ctx l v entry false 1 (out s) := by
  have m := h.movement valid space held pos
  have current := d.advance m space held
  obtain ⟨pc,_,live,index,_⟩ := h.effect valid.ready pos
  refine ⟨current,pc,?_,by decide,fun _ => ?_,live⟩
  · rw [index];rfl
  · exact (h.changed valid.ready pos).2.1.trans h.dest

#print axioms Start.movement
#print axioms Start.launch
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Seed
