import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketPointPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad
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
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure Grants (ctx : Context) (s : State) : Prop extends Records.Installed ctx s where
  write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x28 + 824#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem Grants.start (g : Grants ctx s) (d : Tail.Packet l v caller s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (Transport.stop .real)) (live : s.status = .Running) :
    Start ctx (l.scratch v) s :=
  ⟨pos,d.packet,g.profile,g.code,live,g.write⟩

theorem Start.frameState (h : Start ctx (l.scratch v) s)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller (cpu s) ∧ Caller.Effect l v (frame caller) s.mem (cpu s).mem ∧ (cpu s).status = .Running := by
  obtain ⟨_,stack,ram⟩ := h.state
  obtain ⟨_,live,_,_,keep⟩ := pad_effect s h.write
  refine ⟨⟨⟨stack.trans d.stack,
    (keep.regs 19#5 (by decide)).trans d.cfg,
    (keep.regs 23#5 (by decide)).trans d.scratch,
    (keep.regs 24#5 (by decide)).trans d.out⟩,
    (keep.regs 28#5 (by decide)).trans d.packet⟩,?_,live.trans h.live⟩
  rw [ram,addr _ 824 48,show 524928 + 824 = (525752 : Nat) from rfl]
  have ok := valid.ready.usable 525752 48 (by decide) (by have := valid.ready.space;omega)
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ miss
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 q
    (Crypto.ARM64.Imported.caller_outside_delta _ ok.valid q miss)

#print axioms Grants.start
#print axioms Start.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad
