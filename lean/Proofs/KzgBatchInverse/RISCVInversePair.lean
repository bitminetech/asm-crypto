import Proofs.KzgBatchInverse.RISCVInverse
import Proofs.KzgBatchInverse.RISCVCalls

namespace Crypto.Kzg.BatchInverse.RISCV64.Inversion
open Crypto.Baseline (Address)
open Crypto.Kzg.FrPow.RISCV64
open Crypto.Kzg.FrInverse.Qualified.RISCV64 (entered entered_saved entered_source entered_result entered_exponent
  powerBase prefixEvents)
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

theorem mul_base (base : Address) :
    productBase (powerBase (receiver base .invert)) = receiver base .forward := by
  simp only [productBase,powerBase,receiver,BitVec.add_assoc]
  rfl

theorem child_public {base : Address} (a b : Call base)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (input : a.cpu.reg 10#5 = b.cpu.reg 10#5)
    (output : a.cpu.reg 11#5 = b.cpu.reg 11#5)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5) : PublicCall a.child b.child := by
  have ex : exponentAt a.child.cpu = exponentAt b.child.cpu :=
    congrArg Crypto.Kzg.FrPow.ExponentWords.ofNat (a.exponent.trans b.exponent.symm)
  refine ⟨?_,?_,?_,?_,?_,ex⟩
  all_goals rw [a.childCPU,b.childCPU]
  · rw [entered_saved _ 2#5 (by decide) (by decide),entered_saved _ 2#5 (by decide) (by decide),stack]
  · exact (entered_source _).trans (input.trans (entered_source _).symm)
  · change (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered a.cpu).reg 11 = (Crypto.Kzg.FrInverse.Qualified.RISCV64.entered b.cpu).reg 11
    rw [entered_exponent,entered_exponent,a.pc,b.pc]
  · exact (entered_result _).trans (output.trans (entered_result _).symm)
  · rw [entered_saved _ 1#5 (by decide) (by decide),entered_saved _ 1#5 (by decide) (by decide),link]

def trace {base : Address} (c : Call base) := prefixEvents base ++ serialEvents c.child.cpu

theorem public_trace {base : Address} (a b : Call base) (pub : PublicCall a.child b.child) :
    trace a = trace b := by rw [trace,trace,serial_events_public pub]

theorem bound {base : Address} (c : Call base) : (trace c).length ≤ Inverse.stepBound := by
  have h := serial_events_bound c.child.cpu
  simp only [trace,List.length_append,prefixEvents,List.length_cons,List.length_nil,Inverse.stepBound]
  omega

end Crypto.Kzg.BatchInverse.RISCV64.Inversion
