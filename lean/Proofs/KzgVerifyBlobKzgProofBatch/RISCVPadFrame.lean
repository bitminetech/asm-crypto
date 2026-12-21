import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketPointPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad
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
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure Grants (ctx : Context) (s : CPU) : Prop extends Records.Installed ctx s where
  write : ∀ i < 6, (Crypto.RISCV64.Access.write (s.reg 24#5 + 824#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem Grants.start (g : Grants ctx s) (d : Tail.Packet l v caller s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (Transport.stop .real)) :
    Start ctx (l.scratch v) s :=
  ⟨pos,d.packet,g.profile,g.code,g.entry,g.write⟩

theorem Start.frameState (h : Start ctx (l.scratch v) s)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller (cpu s) ∧ Caller.Effect l v (frame caller) s.mem (cpu s).mem := by
  obtain ⟨_,stack,ram⟩ := h.state
  obtain ⟨_,_,keep⟩ := pad_effect s
  refine ⟨⟨⟨stack.trans d.stack,
    (keep 9#5 (by simp [padKeep,zeroStart,Crypto.Kzg.VerifyImpl.RISCV64.zeroCycle];decide +kernel)).trans d.cfg,
    (keep 21#5 (by simp [padKeep,zeroStart,Crypto.Kzg.VerifyImpl.RISCV64.zeroCycle];decide +kernel)).trans d.scratch,
    (keep 22#5 (by simp [padKeep,zeroStart,Crypto.Kzg.VerifyImpl.RISCV64.zeroCycle];decide +kernel)).trans d.out⟩,
    (keep 24#5 (by simp [padKeep,zeroStart,Crypto.Kzg.VerifyImpl.RISCV64.zeroCycle];decide +kernel)).trans d.packet⟩,?_⟩
  rw [ram,addr _ 824 48,show 524928 + 824 = (525752 : Nat) from rfl]
  have ok := valid.ready.usable 525752 48 (by decide) (by have := valid.ready.space;omega)
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ miss
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 q
    (Crypto.ARM64.Imported.caller_outside_delta _ ok.valid q miss)

#print axioms Grants.start
#print axioms Start.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketPad
