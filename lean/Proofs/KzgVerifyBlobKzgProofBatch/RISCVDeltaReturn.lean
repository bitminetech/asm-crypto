import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaRegisters

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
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

open Tail (Held Passed)
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.RISCV64 (stackRegion outputRegion)
open Crypto.Kzg.G1Fft.RISCV64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

open Crypto.Kzg.FrCanonical.RISCV64 (Invocation result_of_schedule)

theorem canonicalHeld {base : Address} (c : Invocation base)
    (walk : Serial c e t) : Held c.cpu t := by
  obtain ⟨_,_,_,path,_,last⟩ := walk.path
  rw [last]
  obtain ⟨v,ret⟩ := c.native_mul
  have result := result_of_schedule c path ret (Crypto.RISCV64.BorrowAgreement.refl _ _)
  exact ⟨⟨result.calleeSaved 2,
    result.calleeSaved 3,
    result.calleeSaved 4,
    result.calleeSaved 5,
    result.calleeSaved 6,
    result.calleeSaved 7,
    result.calleeSaved 8,
    result.calleeSaved 10,
    result.calleeSaved 11,
    result.calleeSaved 12,
    result.calleeSaved 1,
    result.calleeSaved 9⟩⟩

theorem Front.restored (h : Front ctx (l.scratch v) v.blobs.size i p s) (ret : t.reg 2 = h.cpu.reg 2) :
    t.reg 2 = s.reg 2 := by
  exact ret.trans h.enter.2.2.2.2.2

theorem Negative.passed (h : Negative ctx (l.scratch v) v.blobs.size i s)
    (valid : (l.buffers v).Valid v)
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller))
    (before : Differences.Current v (l.scratch v) s.mem a i row) :
    Passed ctx l v caller s (Negate.out h.cpu) := by
  let c := h.site.child valid.ready (h.current valid.ready before)
  have eq : c.cpu = h.cpu := rfl
  have eff := Crypto.Kzg.VerifyImpl.RISCV64.Neg.completed c
  rw [eq] at eff
  obtain ⟨m,_,regs⟩ := eff
  have kept : Held h.cpu (Negate.out h.cpu) :=
    ⟨⟨regs 9#5 (by decide),
      regs 18#5 (by decide),
      regs 19#5 (by decide),
      regs 20#5 (by decide),
      regs 21#5 (by decide),
      regs 22#5 (by decide),
      regs 23#5 (by decide),
      regs 25#5 (by decide),
      regs 26#5 (by decide),
      regs 27#5 (by decide),
      regs 8#5 (by decide),
      regs 24#5 (by decide)⟩⟩
  have ok := valid.ready.usable 524784 32 (by decide) (by have := valid.ready.space;omega)
  apply (h.registers.trans kept).passed (h.restored (regs 2#5 (by decide))) _ space held
  apply (h.effect).trans
  apply space.slot (Nat.zero_le _) ok
  intro q _ _ miss
  apply m.frame q
  rw [h.site.dst]
  exact miss

#print axioms canonicalHeld
#print axioms Front.restored
#print axioms Negative.passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Delta
