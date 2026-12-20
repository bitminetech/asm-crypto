import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightJourney

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail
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

structure Held (s t : Cpu) : Prop extends Preserves s t

theorem Held.trans (a : Held s t) (b : Held t u) : Held s u :=
  ⟨a.toPreserves.trans b.toPreserves⟩

structure Passed (ctx : Context) (l : Caller.Layout) (v : Input) (caller s t : Cpu) : Prop
    extends Step ctx l v caller s t where
  index : Loops.index t = Loops.index s

theorem Passed.trans (a : Passed ctx l v caller s t) (b : Passed ctx l v caller t u) :
    Passed ctx l v caller s u :=
  ⟨a.toStep.trans b.toStep,b.index.trans a.index⟩

theorem Current.localWord (d : Current l v caller s)
    (space : Caller.Space l v (frame caller)) (same : t.regs.get .rsp = s.regs.get .rsp)
    (localMem : Crypto.BlsMillerLoop.Unchanged (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) (frame caller).localFrame)
    (j : Nat) (fit : j + 8 ≤ 152) :
    t.mem.readSize .q (t.regs.get .rsp + BitVec.ofNat 64 j) =
      s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 j) := by
  have valid := Crypto.HMACSHA256.stackRegion_valid (frame caller).sp (frame caller).own
    (by have := space.room; unfold Crypto.BlsMillerLoop.Stack.fits Crypto.BlsMillerLoop.Stack.size at this; omega)
  rw [same,d.stack,byteView_read64,byteView_read64]
  exact BlsPairingCheck.keep_word
    (localMem.sub (Crypto.HMACSHA256.regionSlice_inside _ j 8 valid fit))
    (Crypto.HMACSHA256.regionSlice_valid _ j 8 valid fit)

#print axioms Current.localWord

theorem Held.passed (a : Held s t) (d : Current l v caller s) (stack : t.regs.get .rsp = s.regs.get .rsp)
    (e : Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem))
    (space : Caller.Space l v (frame caller)) (held : Caller.Borrow ctx.parent l v (frame caller)) :
    Passed ctx l v caller s t :=
  ⟨⟨⟨a.toPreserves.baseRegs,stack,(e.scheduled ctx.parent).progress space held
      (Initialize.split space.room) (by change 80 ≤ 152;decide)⟩⟩,
    d.localWord space stack (e.locals space) 80 (by decide)⟩

theorem Current.child (d : Current l v caller s)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 8#64) :
    t.regs.get .rsp = (frame caller).child := by
  rw [sp,d.stack]
  rfl

#print axioms Held.trans
#print axioms Passed.trans
#print axioms Held.passed
#print axioms Current.child
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Tail
