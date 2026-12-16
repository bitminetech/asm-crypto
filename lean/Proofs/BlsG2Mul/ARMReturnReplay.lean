import Proofs.BlsG2Mul.ARMInitStep
import Proofs.AES128CTR.ARM64Registers
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
theorem return_replay {base : Word} {initial s : State} (pc : s.pc = base+544#64)
    (loaded : (program base).CodeLoaded s.mem) (stack : s.sp = initial.sp-672#64) (live : s.status = .Running)
    (aligned : ((s.sp+576#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : _root_.Fin 12, s.mem.canRead (s.sp+576#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true)
    (saved : ∀ i : _root_.Fin 12, s.mem.read64 (s.sp+576#64+BitVec.ofNat 64 (8*(i.val : Nat))) =
      initial.readReg64 (savedRegister i.val)) :
    LinkedExecution base s (decodedEvents (callerLeave 576) s) (returned s) := by
  exact fragment return_checked pc loaded (return_effect stack live aligned readable saved).1.live

theorem return_status (s : State) : (returned s).readReg64 .x0 = s.readReg64 .x0 := by
  let keep : Nat → Bool := fun r => decide (r = 0)
  have frame : Crypto.AES128CTR.ARM64.RegisterFrame keep s (returned s) := by
    apply Crypto.AES128CTR.ARM64.decoded_register_frame
    simp [returned, Crypto.Poly1305.ARM64.callerLeave, Crypto.AES128CTR.ARM64.preservesRegisters, keep]
    all_goals decide +kernel
  exact frame.regs 0#5 (by decide)

#print axioms return_status
#print axioms return_replay
end Crypto.BlsG2Mul.ARM64
