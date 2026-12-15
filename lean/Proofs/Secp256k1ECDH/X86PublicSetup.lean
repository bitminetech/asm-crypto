import Proofs.Secp256k1ECDH.X86PublicChild

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem store_scalar_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace storeScalar s = parentTrace storeScalar t := by
  have shape : storeScalar =
    [⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .r8), 4⟩,
     ⟨.mov .q (.mem (fromReg .rsp 8)) (.reg .r9), 5⟩,
     ⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r10), 5⟩,
     ⟨.mov .q (.mem (fromReg .rsp 24)) (.reg .r11), 5⟩] := by decide +kernel
  rw [shape]
  simp [parentTrace, observes,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    fromReg, Ea.addr, Ea.offset, storeWord_effect, liveS, liveT, BitVec.add_assoc, pc, sp]
  simp [step, Cpu.stopped, liveS, liveT, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setRip, BitVec.add_assoc, pc, sp]

theorem setup_public {base : Val} {a b : Crypto.Baseline.Authority} {s t : Cpu}
    [Prefix s] (c : Entry base a s) [Prefix t] (d : Entry base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (yesS : valid (inputValue s) = true) (yesT : valid (inputValue t) = true) :
    parentTrace setupMul (tested s) = parentTrace setupMul (tested t) := by
  have x := prepare_mul c yesS
  have y := prepare_mul d yesT
  have startPC := (accepted_pc c yesS).trans (accepted_pc d yesT).symm
  have startSP : (tested s).regs.get .rsp = (tested t).regs.get .rsp := by rw [x.scalarSP, y.scalarSP, sp]
  exact store_scalar_public startPC startSP (native_gate c).live (native_gate d).live

end Crypto.Secp256k1.ECDH.X86_64
