import Proofs.BlsPsi.X86Invocation
import Proofs.BlsFp2Mul.X86Equal

namespace Crypto.BlsPsi.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.BlsPsi2 (readCoordinate)

namespace Mul
export Crypto.BlsFp2Mul.X86_64 (Invocation SamePublic NativeResult Path CallObservation complete full_execution
  public_trace call_length)
end Mul

theorem mul_paired {base : Val} (a b : Mul.Invocation (Child.mulX.base base)) (same : Mul.SamePublic a.cpu b.cpu) :
    ∃ events, events.length = Crypto.BlsFp2Mul.X86_64.traceCount ∧
      Mul.Path a.cpu a.authority a.cpu events (Mul.complete a.cpu) ∧
      Mul.Path b.cpu b.authority b.cpu events (Mul.complete b.cpu) ∧
      Mul.NativeResult a (Mul.complete a.cpu) ∧ Mul.NativeResult b (Mul.complete b.cpu) := by
  obtain ⟨events,l,la,shapeL⟩ := Mul.full_execution a
  obtain ⟨other,r,rb,shapeR⟩ := Mul.full_execution b
  rw [← Mul.public_trace a b same shapeL shapeR] at r
  exact ⟨events,Mul.call_length shapeL,l,r,la,rb⟩

theorem mul_value {base : Val} {a : Mul.Invocation base} {out : Cpu}
    (result : Mul.NativeResult a out) :
    readCoordinate (byteView out.mem) (a.cpu.regs.get .rdi) =
      BlsFp6Mul.product
        (readCoordinate (byteView a.cpu.mem) (a.cpu.regs.get .rsi))
        (readCoordinate (byteView a.cpu.mem) (a.cpu.regs.get .rdx)) := by
  have repr (f : BlsFp2Add.Coefficients) : BlsFp6MulV.representative f.bytes = f.values := by
    unfold BlsFp6MulV.representative BlsFp2Add.Coefficients.bytes BlsFp2Add.Coefficients.values
    rw [BlsFpNeg.ofLE_words,BlsFpNeg.ofLE_words]
  have value := result.value
  rw [← BlsFp6Mul.product_reference,repr,repr] at value
  exact value

end Crypto.BlsPsi.X86_64
