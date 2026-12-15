import Proofs.KzgBatchInverse.X86Inverse
import Proofs.KzgBatchInverse.X86Calls

namespace Crypto.Kzg.BatchInverse.X86_64.Inversion
open Crypto.Baseline (Address)
open Crypto.Kzg.FrPow.X86_64
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

theorem mul_base (adx : Bool) (base : Address) :
    productBase (Inverse.powerBase (receiver adx base .invert)) = receiver adx base .forward := by
  cases adx <;> simp only [productBase,Inverse.powerBase,receiver,BitVec.add_assoc] <;> rfl

theorem child_public {base : Address} (a b : Call base)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (input : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (output : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)) :
    PublicCall a.child b.child := by
  have ex : exponentAt a.child.cpu = exponentAt b.child.cpu :=
    congrArg Crypto.Kzg.FrPow.ExponentWords.ofNat (a.exponent.trans b.exponent.symm)
  refine ⟨?_,?_,?_,?_,ex,?_⟩
  all_goals rw [a.childCPU,b.childCPU]
  all_goals simp (config := {decide := true}) [Inverse.entered,Inverse.located,Inverse.moved,input,output]
  all_goals first | exact stack | exact link

def trace {base : Address} (c : Call base) := Inverse.prefixEvents base ++ serialEvents c.child.cpu

theorem public_trace {base : Address} (a b : Call base) (pub : PublicCall a.child b.child) :
    trace a = trace b := by rw [trace,trace,trace_public pub]

theorem bound {base : Address} (c : Call base) : (trace c).length ≤ Inverse.stepBound := by
  have h := serial_bound c.child.cpu
  simp only [trace,List.length_append,Inverse.prefixEvents,List.length_cons,List.length_nil,Inverse.stepBound]
  omega

end Crypto.Kzg.BatchInverse.X86_64.Inversion
