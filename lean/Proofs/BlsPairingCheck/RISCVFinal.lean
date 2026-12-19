import Proofs.BlsPairingCheck.RISCVPorts
import Proofs.BlsPairingCheck.Grants
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.RISCVCarry
import Proofs.BlsFinalExponentiation.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record Acc Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Returned)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp12Mul (element values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {s t : Crypto.RISCV64.CPU} {l : Layout} {base : Word} {st : Stack}

theorem final_stack (s : Crypto.RISCV64.CPU) : BlsFinalExponentiation.RISCV64.stack s = stackRegion (s.reg 2) 3840 := rfl

theorem FinalArgs.buffers (a : FinalArgs l s) :
    BlsFinalExponentiation.RISCV64.buffers s 2888 = ⟨l.work,l.temp,l.exponent⟩ := by
  change (⟨s.reg 10,s.reg 12,⟨s.reg 11,2888⟩⟩ : BlsFinalExponentiation.Buffers) = _
  rw [a.input,a.output,a.work]
  rfl

theorem FinalArgs.valid (a : FinalArgs l s) (v : Frame l st.full) :
    (BlsFinalExponentiation.RISCV64.buffers s 2888).Valid := by
  rw [a.buffers]
  exact ⟨v.acc,v.temp,v.exponent.valid,by change 8 ≤ 2888;decide,by change 2888 < 2^64;decide,v.workAligned,
    v.temp_window.aligned,v.exponent.aligned,BlsMillerLoop.flip v.acc_temp,
    BlsMillerLoop.flip (v.acc_before 1152 2888 (by decide) (by decide) (by decide)),
    BlsMillerLoop.flip v.temp_exponent⟩


variable {call : BlsFinalExponentiation.RISCV64.Invocation base}

theorem returned_final (h : BlsFinalExponentiation.RISCV64.NativeResult call t) : Returned call.cpu t :=
  ⟨⟨h.saved 2,h.saved 5,h.saved 8,
    h.saved 3,h.saved 4,h.saved 6,h.saved 7,h.saved 9,h.saved 10,
    h.platform 3 (.inl rfl),h.platform 4 (.inr rfl),h.saved 1,h.saved 11,h.saved 12⟩,h.pc,h.sp⟩

theorem FinalArgs.result (a : FinalArgs l call.cpu) (size : call.size = 2888)
    (h : BlsFinalExponentiation.RISCV64.NativeResult call t) :
    values (memory t) l.temp = BlsFinalExponentiation.reference (element (memory call.cpu) l.work) := by
  have w := h.result.2.1
  rw [size,a.buffers] at w
  exact w (by change 2888 ≤ 2888;decide)

theorem FinalArgs.done {answer : Bool} {f : EthLib.Cryptography.Bls.Fp12}
    (a : FinalArgs l call.cpu) (size : call.size = 2888)
    (scan : Scan l answer [] (memory call.cpu) f [])
    (h : BlsFinalExponentiation.RISCV64.NativeResult call t) :
    values (memory t) l.temp = oneValue ↔ answer = true :=
  scan.done (a.result size h)

theorem FinalArgs.impact (a : FinalArgs l call.cpu) (size : call.size = 2888)
    (frame : Frame l st.full) (fits : st.fits) (room : 3840 ≤ st.depth)
    (top : call.cpu.reg 2 = st.child)
    (h : BlsFinalExponentiation.RISCV64.NativeResult call t) : Impact l st (memory call.cpu) (memory t) := by
  have e : Effect l.scratch (stackRegion st.child 3840) (memory call.cpu) (memory t) := by
    intro p outside away
    rw [← top,← final_stack] at away
    apply h.frame
    rintro (stk|out|tmp)
    · exact away stk
    · change (record (call.cpu.reg 12)).Contains p at out
      rw [a.output] at out
      exact outside (frame.temp_in p out)
    · change (⟨call.cpu.reg 11,call.size⟩ : Region).Contains p at tmp
      rw [a.work,size] at tmp
      exact outside (frame.exponent.inside p tmp)
  exact e.impact frame fits room (fun _ z => z)

#print axioms final_stack
#print axioms FinalArgs.buffers
#print axioms FinalArgs.valid
#print axioms returned_final
#print axioms FinalArgs.result
#print axioms FinalArgs.done
#print axioms FinalArgs.impact

end Crypto.BlsPairingCheck.RISCV64
