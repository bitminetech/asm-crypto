import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFieldMul
import Proofs.KzgVerifyImpl.RISCVNeg

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Negate
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.KzgFrNeg.RISCV64 (Invocation inputAddr resultAddr)

variable {base : Address}
abbrev Call := Invocation
abbrev out := Crypto.KzgFrNeg.RISCV64.run

structure Run (a : Call base) (xs : Log) : Prop where
  path : Crypto.Poly1305.RISCV64.Replay Crypto.KzgFrNeg.riscvInstructions base a.cpu
    Crypto.KzgFrNeg.RISCV64.program xs (out a.cpu)
  length : xs.length ≤ 64

theorem pair (a b : Call base)
    (stack : a.cpu.reg 2 = b.cpu.reg 2)
    (left : a.cpu.reg 10 = b.cpu.reg 10)
    (dest : a.cpu.reg 11 = b.cpu.reg 11)
    (link : a.cpu.reg 1 = b.cpu.reg 1) :
    ∃ xs, Run a xs ∧ Run b xs := by
  obtain ⟨_,_,_,e⟩ := Crypto.Kzg.VerifyImpl.RISCV64.Neg.replay a
  obtain ⟨_,_,_,f⟩ := Crypto.Kzg.VerifyImpl.RISCV64.Neg.replay b
  have here := a.pc.trans b.pc.symm
  have same := Crypto.KzgFrNeg.RISCV64.path_public e f ⟨here,link,stack,dest,left⟩
  have e := e.full
  have f := f.full
  rw [← same] at f
  exact ⟨_,⟨e,by rw [e.event_count];decide +kernel⟩,⟨f,by rw [f.event_count];decide +kernel⟩⟩

theorem back (a : Call base) :
    Back a.cpu (out a.cpu) ∧ (out a.cpu).reg 8 = a.cpu.reg 8 ∧ (out a.cpu).reg 27 = a.cpu.reg 27 := by
  obtain ⟨_,pc,regs⟩ := Crypto.Kzg.VerifyImpl.RISCV64.Neg.completed a
  exact ⟨⟨pc.trans (Crypto.HMACSHA256.RISCV64.aligned_link _ a.returnAligned),
    regs 2#5 (by decide),
    regs 9#5 (by decide),
    regs 18#5 (by decide),
    regs 19#5 (by decide),
    regs 20#5 (by decide),
    regs 21#5 (by decide),
    regs 22#5 (by decide),
    regs 23#5 (by decide),
    regs 24#5 (by decide),
    regs 25#5 (by decide),
    regs 26#5 (by decide)⟩,regs 8 (by decide),regs 27 (by decide)⟩

theorem written (a : Call base) {x : Fr}
    (left : residue a.cpu.mem (inputAddr a.cpu) = encodeValue x) :
    residue (out a.cpu).mem (resultAddr a.cpu) = encodeValue (-x) ∧
    Outside ⟨resultAddr a.cpu,32⟩ a.cpu.mem (out a.cpu).mem :=
  Scalar.negative (Crypto.Kzg.VerifyImpl.RISCV64.Neg.completed a).1 left

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Negate
