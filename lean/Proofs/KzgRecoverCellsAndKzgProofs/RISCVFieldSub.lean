import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformRoots
import Proofs.KzgFft.RISCVReturned
import Proofs.KzgRecoverCellsAndKzgProofs.ScalarResult

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Subtract
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.Fft (LeafResult)
open EthLib.Cryptography.Bls (Fr)
open private native_path from Proofs.KzgFrSub.RISCVEqual

variable {base : Address}

abbrev Call := Crypto.Kzg.FrSub.RISCV64.Invocation

def cost := Crypto.Kzg.FrSub.RISCV64.code.length

def out (s : CPU) := Crypto.P256.ModAdd.RISCV64.execute Crypto.Kzg.FrSub.RISCV64.code s

structure Run (j : Call base) (xs : Log) : Prop where
  path : Crypto.P256.ModAdd.RISCV64.Linked.Replay FrSub.riscvInstructions base j.cpu xs (out j.cpu)
  length : xs.length = cost

theorem pair (a b : Call base)
    (stack : a.cpu.reg 2 = b.cpu.reg 2)
    (left : a.cpu.reg 10 = b.cpu.reg 10)
    (right : a.cpu.reg 11 = b.cpu.reg 11)
    (dest : a.cpu.reg 12 = b.cpu.reg 12)
    (link : a.cpu.reg 1 = b.cpu.reg 1) :
    ∃ xs, Run a xs ∧ Run b xs := by
  have one := native_path a
  have two := native_path b
  have same := Crypto.Kzg.FrSub.RISCV64.public_trace (s := a.cpu) (t := b.cpu)
    ⟨a.pc.trans b.pc.symm,left,right,dest,link,stack⟩
  rw [← same] at two
  have len := Crypto.AES128CTR.RISCV64.observations_length Crypto.Kzg.FrSub.RISCV64.code a.cpu
  exact ⟨_,⟨one,len⟩,⟨two,len⟩⟩

theorem back (a : Call base) : Back a.cpu (out a.cpu) ∧ (out a.cpu).reg 8 = a.cpu.reg 8 ∧ (out a.cpu).reg 27 = a.cpu.reg 27 := by
  have r := (Crypto.Kzg.Fft.RISCV64.Sub.answer_correct a).1
  have kept := Crypto.Kzg.FrSub.RISCV64.Quotient.preserves_registers a.cpu
  exact ⟨⟨r.pc,r.stack,r.dest,r.source,r.count,r.index,r.input,r.output,r.inverse,r.cursor,
    r.root,kept 26 (by decide)⟩,kept 8 (by decide),kept 27 (by decide)⟩

theorem written (a : Call base) {x y : Fr}
    (left : residue a.cpu.mem (a.cpu.reg 10) = encodeValue x)
    (right : residue a.cpu.mem (a.cpu.reg 11) = encodeValue y) :
    residue (out a.cpu).mem (a.cpu.reg 12) = encodeValue (x-y) ∧
    Outside ⟨a.cpu.reg 12,32⟩ a.cpu.mem (out a.cpu).mem :=
  Scalar.difference (Crypto.Kzg.Fft.RISCV64.Sub.answer_correct a).2 left right

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Subtract
