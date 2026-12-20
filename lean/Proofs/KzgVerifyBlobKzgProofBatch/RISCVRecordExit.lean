import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRecordSites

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
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
variable {row : RowLog} {trace : Trace} {base : CPU}
open Crypto.RISCV64 (Access MemorySchedule)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants)
open Crypto.AES128CTR.RISCV64.Op (core)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

structure ExitAccess (ctx : Context) (s : CPU) : Prop extends Installed ctx s where
  counter : Loops.Counter .transcript s

theorem Current.slot (d : Current l v entry s)
    (space : Caller.Space l v (frame entry)) (j : Nat) (fits : j + 8 ≤ 48) :
    (⟨s.reg 2 + BitVec.ofNat 64 j,8⟩ : Region).Valid ∧
    (⟨s.reg 2 + BitVec.ofNat 64 j,8⟩ : Region).Disjoint (l.scratch v) := by
  have b := Initialize.split space.room
  rw [d.stack]
  have sub := Crypto.HMACSHA256.regionSlice_inside _ j 8 b.localValid fits
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ j 8 b.localValid fits,
    fun q hit => space.scratch q ⟨b.localIn q (sub q hit.1),hit.2⟩⟩

open Crypto.RISCV64 (Instruction Width)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)

theorem reload (s : CPU) : (execute (Copy.Setup.ops true) s).reg 17 = s.mem.read64 (s.reg 2 + 40) := by
  simp (config := {decide := true}) [execute,Copy.Setup.ops,Copy.Setup.source,
    add,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,CPU.advance,CPU.put,CPU.reg]

theorem Transfer.reload (h : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) s xs t) :
    t.reg 17 = BitVec.ofNat 64 i := by
  have done := h.entry.enter.2.1.prefix_copy h.valid (show 6 ≤ 6 from le_rfl)
  rw [h.done]
  exact (done.preserved 17 (by decide) (by decide) (by decide) (by decide)).trans
    ((Records.reload s).trans h.entry.idx)

theorem Transfer.exit (h : Transfer ctx (((l.buffers v).layout v i).row.point (l.buffers v).proofs true) s xs t)
    (d : Current l v entry s) (valid : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (space : Caller.Space l v (frame entry)) (held : Caller.Borrow ctx.parent l v (frame entry))
    (a : ExitAccess ctx t) : Cursor.Exit ctx.profile ctx.base (l.scratch v) v.blobs.size i t := by
  have m := h.movement space held rfl
  have endState := d.advance m space held
  have count := endState.count space valid
  have small : i < 2^64 := lt.trans (count ▸ (t.reg 23).isLt)
  have pos := h.result.2.2
  have slot := endState.slot space 40 (by decide)
  refine ⟨slot.1,slot.2,?_,a.profile,pos,?_,count,a.code,a.entry,a.counter⟩
  · rw [h.done,(h.entry.run h.valid).2.2.2]
    exact Transcript.proof_end _ _
  · change (t.reg 17).toNat = i
    rw [h.reload,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

#print axioms Current.slot
#print axioms reload
#print axioms Transfer.reload
#print axioms Transfer.exit
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
