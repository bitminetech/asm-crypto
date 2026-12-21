import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketSaved

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront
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

open PacketSetup (Kind)
variable {kind : Kind}

structure Access (ctx : Context) (kind : Kind) (s : CPU) : Prop extends Records.Installed ctx s where
  read : Crypto.AES128CTR.RISCV64.DataGrants ((PacketSetup.ops kind).map Crypto.AES128CTR.RISCV64.Op.core) s

def Access.front (g : Access ctx kind s)
    (d : Tail.Packet l v caller s)
    (pos : s.pc = ctx.base + BitVec.ofNat 64 (PacketSetup.offset kind)) :
    Front ctx (l.scratch v) l.settings l.valid kind s := by
  refine ⟨⟨fun _ => d.cfg,d.packet,fun _ => d.scratch,fun _ => d.out,
    g.profile,pos,g.code,g.entry,g.read⟩,_,rfl⟩

theorem Front.registers (h : Front ctx (l.scratch v) l.settings l.valid kind s) : Tail.Held s h.cpu := by
  rw [h.actual]
  exact PacketSetup.held kind ctx.profile ctx.base s

theorem Front.flipStack (h : Front ctx (l.scratch v) l.settings l.valid .flip s) (d : Tail.Packet l v caller s) :
    h.cpu.reg 2 = (frame caller).child := by
  have eq : h.cpu.reg 2 = s.reg 2 := h.stack
  rw [eq,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem Front.effect (h : Front ctx (l.scratch v) l.settings l.valid kind s) :
    Caller.Effect l v (frame caller) s.mem h.cpu.mem := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2]
  exact Caller.Effect.refl _ _ _ _

#print axioms Access.front
#print axioms Front.registers
#print axioms Front.flipStack
#print axioms Front.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketFront
