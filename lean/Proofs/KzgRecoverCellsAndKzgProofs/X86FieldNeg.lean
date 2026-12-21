import Proofs.KzgRecoverCellsAndKzgProofs.X86FieldMul
import Proofs.KzgVerifyImpl.X86Neg

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Negate
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Transform (Log Back)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Crypto.X86_64 (byteView)
open Crypto.KzgFrNeg.X86_64 (Invocation inputAddr resultAddr)

variable {base : Address}
abbrev Call := Invocation
abbrev out := Crypto.KzgFrNeg.X86_64.run

structure Run (a : Call base) (xs : Log) : Prop where
  path : Crypto.KzgFrNeg.X86_64.Replay Crypto.KzgFrNeg.x86Instructions base a.authority a.cpu
    Crypto.KzgFrNeg.X86_64.program xs (out a.cpu)
  length : xs.length ≤ 64

theorem pair (a b : Call base)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (left : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (dest : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi) :
    ∃ xs, Run a xs ∧ Run b xs := by
  obtain ⟨_,e⟩ := Crypto.Kzg.VerifyImpl.X86_64.Neg.replay a
  obtain ⟨_,f⟩ := Crypto.Kzg.VerifyImpl.X86_64.Neg.replay b
  have here := a.pc.trans b.pc.symm
  have same := Crypto.KzgFrNeg.X86_64.public_trace e f ⟨here,left,dest,stack⟩ a.pc
  rw [← same] at f
  exact ⟨_,⟨e,by rw [e.event_count];decide +kernel⟩,⟨f,by rw [f.event_count];decide +kernel⟩⟩

theorem back (a : Call base) :
    Back a.cpu (out a.cpu) := by
  obtain ⟨_,pc,sp,live,regs⟩ := Crypto.Kzg.VerifyImpl.X86_64.Neg.completed a
  exact ⟨pc,sp,live,
    regs .rbx (by decide) (by decide),
    regs .rbp (by decide) (by decide),
    regs .r12 (by decide) (by decide),
    regs .r13 (by decide) (by decide),
    regs .r14 (by decide) (by decide),
    regs .r15 (by decide) (by decide)⟩

theorem written (a : Call base) {x : Fr}
    (left : residue (byteView a.cpu.mem) (inputAddr a.cpu) = encodeValue x) :
    residue (byteView (out a.cpu).mem) (resultAddr a.cpu) = encodeValue (-x) ∧
    Outside ⟨resultAddr a.cpu,32⟩ (byteView a.cpu.mem) (byteView (out a.cpu).mem) :=
  Scalar.negative (Crypto.Kzg.VerifyImpl.X86_64.Neg.completed a).1 left

#print axioms pair
#print axioms back
#print axioms written
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Negate
