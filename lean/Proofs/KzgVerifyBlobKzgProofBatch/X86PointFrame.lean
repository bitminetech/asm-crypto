import Proofs.KzgVerifyBlobKzgProofBatch.X86GeneratorPlan
import Proofs.KzgVerifyBlobKzgProofBatch.X86PointNative

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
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

open Tail (Held Passed)
open PointSetup (Kind)
open Differences (multiple)
variable {kind : Kind} {tr : Trace}

theorem Front.registers (h : Front ctx (l.scratch v) v.blobs.size i kind s) : Held s h.cpu := by
  rw [h.actual]
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := PointSetup.saved kind ctx.profile ctx.base s h.start.live
  exact ⟨⟨a0,a1,a2,a3,a4,a5⟩⟩

theorem Front.child (h : Front ctx (l.scratch v) v.blobs.size i kind s) (d : Tail.Current l v caller s) :
    h.cpu.regs.get .rsp = (frame caller).child :=
  d.child h.enter.2.2.2.2.2.2.1

theorem Front.effect (h : Front ctx (l.scratch v) v.blobs.size i kind s) (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller)) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView h.cpu.mem) := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.2.1,byteView_write64,PointArgs.sp,d.stack]
  have same := fun q => BlsPairingCheck.outside_store (byteView s.mem)
    (Dispatch.link 5 (PointSetup.call kind) ctx.base) space.link q
  exact ⟨fun q hq => same q (fun bad => space.linkScratch q ⟨bad,space.valid.header_in q hq⟩),
    fun q _ away _ => same q away⟩

theorem Front.restored (h : Front ctx (l.scratch v) v.blobs.size i kind s) (ret : t.regs.get .rsp = h.cpu.regs.get .rsp + 8#64) :
    t.regs.get .rsp = s.regs.get .rsp := by
  have eq : h.cpu.regs.get .rsp = s.regs.get .rsp - 8#64 := h.enter.2.2.2.2.2.2.1
  rw [ret,eq];bv_omega

theorem savedHeld (h : t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .rbp = s.regs.get .rbp ∧
    t.regs.get .r12 = s.regs.get .r12 ∧
    t.regs.get .r14 = s.regs.get .r14 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.regs.get .r13 = s.regs.get .r13) : Held s t := by
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := h
  exact ⟨⟨a0,a1,a2,a3,a4,a5⟩⟩

#print axioms Front.registers
#print axioms Front.child
#print axioms Front.effect
#print axioms Front.restored
#print axioms savedHeld
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointFront
