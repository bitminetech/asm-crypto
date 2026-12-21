import Proofs.KzgRecoverCellsAndKzgProofs.ARMFieldMul
import Proofs.KzgVerifyImpl.ARMNeg

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Negate
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.KzgFrNeg.ARM64 (Invocation inputAddr resultAddr)

variable {base : Address}
abbrev Call := Invocation
abbrev out := Crypto.KzgFrNeg.ARM64.run

structure Run (a : Call base) (xs : Log) : Prop where
  path : Crypto.Poly1305.ARM64.Replay (Crypto.KzgFrNeg.ARM64.image base) a.cpu
    Crypto.KzgFrNeg.ARM64.program xs (out a.cpu)
  length : xs.length ≤ 64

theorem pair (a b : Call base)
    (stack : a.cpu.sp = b.cpu.sp)
    (left : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (dest : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) :
    ∃ xs, Run a xs ∧ Run b xs := by
  obtain ⟨_,e⟩ := Crypto.Kzg.VerifyImpl.ARM64.Neg.replay a
  obtain ⟨_,f⟩ := Crypto.Kzg.VerifyImpl.ARM64.Neg.replay b
  have here := a.pc.trans b.pc.symm
  have same := Crypto.KzgFrNeg.ARM64.public_trace e f
    ⟨here,stack,by
      intro r hr
      change r ∈ ([0,1,30] : List (BitVec 5)) at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact left
      · exact dest
      · exact link⟩
  rw [← same] at f
  exact ⟨_,⟨e,by rw [e.event_count];decide +kernel⟩,⟨f,by rw [f.event_count];decide +kernel⟩⟩

theorem back (a : Call base) :
    Back a.cpu (out a.cpu) := by
  obtain ⟨_,pc,sp,live,regs⟩ := Crypto.Kzg.VerifyImpl.ARM64.Neg.completed a
  exact ⟨pc,sp,live,
    regs.regs 19#5 (by decide),
    regs.regs 20#5 (by decide),
    regs.regs 21#5 (by decide),
    regs.regs 22#5 (by decide),
    regs.regs 23#5 (by decide),
    regs.regs 24#5 (by decide),
    regs.regs 25#5 (by decide),
    regs.regs 26#5 (by decide),
    regs.regs 27#5 (by decide),
    regs.regs 28#5 (by decide)⟩

theorem written (a : Call base) {x : Fr}
    (left : residue a.cpu.mem (inputAddr a.cpu) = encodeValue x) :
    residue (out a.cpu).mem (resultAddr a.cpu) = encodeValue (-x) ∧
    Outside ⟨resultAddr a.cpu,32⟩ a.cpu.mem (out a.cpu).mem :=
  Scalar.negative (Crypto.Kzg.VerifyImpl.ARM64.Neg.completed a).1 left

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Negate
