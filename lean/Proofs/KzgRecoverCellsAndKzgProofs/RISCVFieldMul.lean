import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFieldSub
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVWeightMul

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Multiply
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.Kzg.FrMul.RISCV64 (Invocation leftRegion rightRegion resultRegion stackRegion)

variable {base : Address}
abbrev Call := Invocation
abbrev Run (a : Call base) := Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.Run a
abbrev out := Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.out
def cost := Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.cost

theorem pair (a b : Call base)
    (stack : a.cpu.reg 2 = b.cpu.reg 2)
    (left : a.cpu.reg 10 = b.cpu.reg 10)
    (right : a.cpu.reg 11 = b.cpu.reg 11)
    (dest : a.cpu.reg 12 = b.cpu.reg 12)
    (link : a.cpu.reg 1 = b.cpu.reg 1) :
    ∃ xs, Run a xs ∧ Run b xs :=
  Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Multiply.pair a b stack left right dest link

theorem back (a : Call base) {xs : Log} (h : Run a xs) :
    Back a.cpu (out a.cpu) ∧ (out a.cpu).reg 8 = a.cpu.reg 8 ∧ (out a.cpu).reg 27 = a.cpu.reg 27 := by
  have r := h.returned
  have fixed := Crypto.Kzg.FrMul.RISCV64.result_from_agreement a h.path (BorrowAgreement.refl _ _)
  exact ⟨⟨r.pc,r.stack,fixed.saved 9#5 (by decide),
    fixed.saved 18#5 (by decide),
    fixed.saved 19#5 (by decide),
    fixed.saved 20#5 (by decide),
    fixed.saved 21#5 (by decide),
    fixed.saved 22#5 (by decide),
    fixed.saved 23#5 (by decide),
    fixed.saved 24#5 (by decide),
    fixed.saved 25#5 (by decide),
    fixed.saved 26#5 (by decide)⟩,fixed.saved 8#5 (by decide),fixed.saved 27#5 (by decide)⟩

theorem written (a : Call base) {x y : Fr}
    (left : residue a.cpu.mem (leftRegion a.cpu).base = encodeValue x)
    (right : residue a.cpu.mem (rightRegion a.cpu).base = encodeValue y) :
    residue (out a.cpu).mem (resultRegion a.cpu).base = encodeValue (x*y) ∧
    ∀ q, ¬(resultRegion a.cpu).Contains q → ¬(stackRegion a.cpu).Contains q →
      (out a.cpu).mem.cells q = a.cpu.mem.cells q := by
  have eff := Crypto.Kzg.BatchInverse.RISCV64.Multiply.effect a x y left right
  have frame := Crypto.Kzg.BatchInverse.RISCV64.Multiply.stack_effect a
  exact ⟨eff.result,fun q away safe => (eff.frame q away).trans (frame q safe)⟩

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Multiply
