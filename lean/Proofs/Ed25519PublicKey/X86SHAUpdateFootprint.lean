import Proofs.Ed25519PublicKey.X86CallerSHAUpdateAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64

def updateMem (r : GPR) (off : Val) : Operand := .mem {base := some r, disp := off}

theorem updateDescriptorCode_eq : updateDescriptorCode =
    [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rax) (updateMem .rsi 8), 4⟩,
    ⟨.mov .q (.reg .r12) (updateMem .rsi 16), 4⟩,
    ⟨.lea .q .rbp {base := some .rsi, index := some .rax}, 4⟩,
    ⟨.mov .q (.reg .rax) (updateMem .rbx 64), 4⟩, ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩,
    ⟨.bin .and .q (.reg .r13) (.imm 127#64), 4⟩, ⟨.bin .add .q (.reg .rax) (.reg .r12), 3⟩,
    ⟨.mov .q (updateMem .rbx 64) (.reg .rax), 4⟩] := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedUpdateDescriptor_dataEvents (s : Cpu) (live : s.ms = none) :
    (blockObservation updateDescriptorCode s).flatMap (fun e => e.2.2) =
      [⟨false, s.regs.get .rsi + 8#64, 8⟩, ⟨false, s.regs.get .rsi + 16#64, 8⟩,
       ⟨false, s.regs.get .rdi + 64#64, 8⟩, ⟨true, s.regs.get .rdi + 64#64, 8⟩] := by
  simp (config := {decide := true}) [blockObservation, updateDescriptorCode_eq, updateMem,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Ea.addr, Ea.offset, Scale.toVal,
    Value.writeView, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

end Crypto.Ed25519.PublicKey.X86_64
