import Proofs.KzgVerifyBlobKzgProofBatch.RISCVChallengeJourney

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {entry s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)

structure GateAccess (ctx : Context) (s : CPU) : Prop extends Records.Installed ctx s

structure CopyAccess (ctx : Context) (l : Caller.Layout) (v : Input) (s : CPU) : Prop where
  pool : Literal s.mem (literal ctx.base) (l.scratch v)
  front : DataGrants (selectOps.map core) s
  middle : ∀ i < 4, DataGrants (cycleOps.map core) (copies (initial s) i)
  last : DataGrants (reset.map core) (copies (initial s) 4)

theorem enter (d : Records.Current l v entry s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame entry))
    (pos : s.pc = ctx.base + 600#64) (g : GateAccess ctx s) :
    Guard ctx v.blobs.size s :=
  ⟨g.profile,pos,d.count space valid,g.code,g.entry⟩

theorem Guard.movement (h : Guard ctx v.blobs.size s) :
    Movement ctx l v entry s (branch s) := by
  rw [h.effect]
  exact ⟨by constructor <;> rfl,rfl,Caller.Progress.refl _ _ _ _ _ _ _⟩

theorem Guard.begin (h : Guard ctx v.blobs.size s) (d : Records.Current l v entry s)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (pos : 0 < v.blobs.size) (g : CopyAccess ctx l v (branch s)) :
    Start ctx (l.scratch v) v.blobs.size (branch s) := by
  have loc := d.advance h.movement space held
  have pc := h.state.1
  rw [if_neg (Nat.ne_of_gt pos)] at pc
  have slot := loc.slot space 40 (by decide)
  refine ⟨h.profile,pc,?_,?_,?_,g.pool,slot.1,slot.2,g.front,g.middle,g.last⟩
  · rw [h.effect];exact ⟨h.image.bytes,h.image.readOnly⟩
  · rw [h.effect];exact ⟨h.code.align,h.code.executable⟩
  · have power := loc.tables.columns.powers
    rw [BitVec.add_zero] at power
    exact power

#print axioms enter
#print axioms Guard.movement
#print axioms Guard.begin
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
