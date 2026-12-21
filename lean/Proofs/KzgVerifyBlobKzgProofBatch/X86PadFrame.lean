import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketPointPlan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad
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

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure Grants (ctx : Context) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s padCode

theorem Grants.start (g : Grants ctx s) (d : Tail.Packet l v caller s)
    (pos : s.rip = ctx.base + BitVec.ofNat 64 (Transport.stop .real)) (live : s.ms = none) :
    Start ctx (l.scratch v) s :=
  ⟨pos,d.packet,g.profile,g.code,g.entry,live,g.ready⟩

theorem Start.frameState (h : Start ctx (l.scratch v) s)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller)) :
    Tail.Packet l v caller (cpu s) ∧ Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView (cpu s).mem) ∧ (cpu s).ms = none := by
  obtain ⟨_,stack,ram⟩ := h.state
  obtain ⟨_,live,_,keep⟩ := pad_effect s h.live
  refine ⟨⟨⟨stack.trans d.stack,
    (keep .rbx (by decide) (by decide)).trans d.cfg,
    (keep .r14 (by decide) (by decide)).trans d.scratch,
    (keep .r15 (by decide) (by decide)).trans d.out⟩,
    (keep .r12 (by decide) (by decide)).trans d.packet⟩,?_,live⟩
  rw [ram,addr _ 824 48,show 524928 + 824 = (525752 : Nat) from rfl]
  have ok := valid.ready.usable 525752 48 (by decide) (by have := valid.ready.space;omega)
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ miss
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 q
    (Crypto.ARM64.Imported.caller_outside_delta _ ok.valid q miss)

#print axioms Grants.start
#print axioms Start.frameState
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketPad
