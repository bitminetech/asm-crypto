import Proofs.KzgRecoverCellsAndKzgProofs.X86FieldSub
import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightMul

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Multiply
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.X86_64 (byteView)
open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion scratchRegion)

variable {base : Address}
abbrev Call := Invocation
abbrev Run (a : Call base) := Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.Run a
abbrev out := Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.out
def cost := Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.cost

theorem pair (a b : Call base)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (left : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (right : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (dest : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx) :
    ∃ xs, Run a xs ∧ Run b xs :=
  Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.pair a b stack left right dest

theorem back (a : Call base) {xs : Log} (h : Run a xs) :
    Back a.cpu (out a.cpu) := by
  have r := h.returned
  exact ⟨r.pc,r.stack,r.live,r.dest,r.source,r.count,r.index,r.input,r.output⟩

theorem written (a : Call base) {x y : Fr}
    (left : residue (byteView a.cpu.mem) (leftRegion a.cpu).base = encodeValue x)
    (right : residue (byteView a.cpu.mem) (rightRegion a.cpu).base = encodeValue y) :
    residue (byteView (out a.cpu).mem) (resultRegion a.cpu).base = encodeValue (x*y) ∧
    ∀ q, ¬(resultRegion a.cpu).Contains q → ¬(scratchRegion a.cpu).Contains q →
      (byteView (out a.cpu).mem).cells q = (byteView a.cpu.mem).cells q := by
  have eff := Crypto.Kzg.BatchInverse.X86_64.Multiply.effect a x y left right
  have frame := Crypto.Kzg.BatchInverse.X86_64.Multiply.stack_effect a
  exact ⟨eff.result,fun q away safe => (eff.frame q away).trans (frame q safe)⟩

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Multiply
