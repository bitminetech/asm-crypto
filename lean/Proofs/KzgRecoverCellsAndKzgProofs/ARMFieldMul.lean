import Proofs.KzgRecoverCellsAndKzgProofs.ARMFieldSub
import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightMul

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Multiply
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.Kzg.FrMul.ARM64 (Invocation leftRegion rightRegion resultRegion)

variable {base : Address}
abbrev Call := Invocation
abbrev Run (a : Call base) := Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply.Run a
abbrev out := Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply.out
def cost := Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply.cost

theorem pair (a b : Call base)
    (stack : a.cpu.sp = b.cpu.sp)
    (left : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (right : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (dest : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) :
    ∃ xs, Run a xs ∧ Run b xs :=
  Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Multiply.pair a b stack left right dest link

theorem back (a : Call base) {xs : Log} (h : Run a xs) :
    Back a.cpu (out a.cpu) := by
  have r := h.returned
  have fixed : RegisterFrame nativeSaved a.cpu (Crypto.Kzg.FrMul.ARM64.execute a.cpu) :=
    decoded_register_frame nativeSaved Crypto.Kzg.FrMul.ARM64.code a.cpu (by decide +kernel)
  exact ⟨r.pc,r.stack,r.live,fixed.regs 19#5 (by decide),
    fixed.regs 20#5 (by decide),
    fixed.regs 21#5 (by decide),
    fixed.regs 22#5 (by decide),
    fixed.regs 23#5 (by decide),
    fixed.regs 24#5 (by decide),
    fixed.regs 25#5 (by decide),
    fixed.regs 26#5 (by decide),
    fixed.regs 27#5 (by decide),
    fixed.regs 28#5 (by decide +kernel)⟩

theorem written (a : Call base) {x y : Fr}
    (left : residue a.cpu.mem (leftRegion a.cpu).base = encodeValue x)
    (right : residue a.cpu.mem (rightRegion a.cpu).base = encodeValue y) :
    residue (out a.cpu).mem (resultRegion a.cpu).base = encodeValue (x*y) ∧
    ∀ q, ¬(resultRegion a.cpu).Contains q →
      (out a.cpu).mem.cells q = a.cpu.mem.cells q := by
  have eff := Crypto.Kzg.BatchInverse.ARM64.Multiply.effect a x y left right
  exact ⟨eff.result,eff.frame⟩

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Multiply
