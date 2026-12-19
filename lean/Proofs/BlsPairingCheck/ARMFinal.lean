import Proofs.BlsPairingCheck.ARMPorts
import Proofs.BlsPairingCheck.Grants
import Proofs.BlsPairingCheck.Impact
import Proofs.BlsMillerLoop.ARMCarry
import Proofs.BlsFinalExponentiation.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop (Stack Within record Acc Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Returned)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFp12Mul (element values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {s t : Arm64.State} {l : Layout} {base : Word} {st : Stack}

theorem final_stack (s : Arm64.State) : BlsFinalExponentiation.ARM64.stack s = stackRegion (s.sp) 3760 := rfl

theorem FinalArgs.buffers (a : FinalArgs l s) :
    BlsFinalExponentiation.ARM64.buffers s 2888 = ⟨l.work,l.temp,l.exponent⟩ := by
  change (⟨s.readReg64 .x0,s.readReg64 .x2,⟨s.readReg64 .x1,2888⟩⟩ : BlsFinalExponentiation.Buffers) = _
  rw [a.input,a.output,a.work]
  rfl

theorem FinalArgs.valid (a : FinalArgs l s) (v : Frame l st.full) :
    (BlsFinalExponentiation.ARM64.buffers s 2888).Valid := by
  rw [a.buffers]
  exact ⟨v.acc,v.temp,v.exponent.valid,by change 8 ≤ 2888;decide,by change 2888 < 2^64;decide,v.workAligned,
    v.temp_window.aligned,v.exponent.aligned,BlsMillerLoop.flip v.acc_temp,
    BlsMillerLoop.flip (v.acc_before 1152 2888 (by decide) (by decide) (by decide)),
    BlsMillerLoop.flip v.temp_exponent⟩


variable {call : BlsFinalExponentiation.ARM64.Invocation base}

theorem returned_final (h : BlsFinalExponentiation.ARM64.NativeResult call t) : Returned call.cpu t :=
  ⟨⟨h.saved 2,h.saved 5,h.saved 8,
    h.saved 3,h.saved 4,h.saved 6,h.saved 7,h.saved 9,h.platform.register,
    h.saved 10,h.saved 11,h.saved 0,h.platform.vectors,h.platform.fpsr,h.platform.thread⟩,
    h.pc,h.stack,h.live⟩

theorem FinalArgs.result (a : FinalArgs l call.cpu) (size : call.size = 2888)
    (h : BlsFinalExponentiation.ARM64.NativeResult call t) :
    values (memory t) l.temp = BlsFinalExponentiation.reference (element (memory call.cpu) l.work) := by
  have w := h.outcome.2.1
  rw [size,a.buffers] at w
  exact w (by change 2888 ≤ 2888;decide)

theorem FinalArgs.done {answer : Bool} {f : EthLib.Cryptography.Bls.Fp12}
    (a : FinalArgs l call.cpu) (size : call.size = 2888)
    (scan : Scan l answer [] (memory call.cpu) f [])
    (h : BlsFinalExponentiation.ARM64.NativeResult call t) :
    values (memory t) l.temp = oneValue ↔ answer = true :=
  scan.done (a.result size h)

theorem FinalArgs.impact (a : FinalArgs l call.cpu) (size : call.size = 2888)
    (frame : Frame l st.full) (fits : st.fits) (room : 3760 ≤ st.depth)
    (top : call.cpu.sp = st.child)
    (h : BlsFinalExponentiation.ARM64.NativeResult call t) : Impact l st (memory call.cpu) (memory t) := by
  have e : Effect l.scratch (stackRegion st.child 3760) (memory call.cpu) (memory t) := by
    intro p outside away
    rw [← top,← final_stack] at away
    apply h.outside
    rintro (stk|out|tmp)
    · exact away stk
    · change (record (call.cpu.readReg64 .x2)).Contains p at out
      rw [a.output] at out
      exact outside (frame.temp_in p out)
    · change (⟨call.cpu.readReg64 .x1,call.size⟩ : Region).Contains p at tmp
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

end Crypto.BlsPairingCheck.ARM64
