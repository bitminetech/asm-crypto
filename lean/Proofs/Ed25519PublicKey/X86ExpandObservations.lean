import Proofs.Ed25519PublicKey.X86ExpandImages
import Proofs.SHA512Block.X86BlockPublicReplay
import Proofs.Ed25519PublicKey.X86SharedRegisterTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64
open Crypto.BlsFpNeg.X86_64 (localAccesses)

def headerEvents (pc stack : Val) : List Event :=
  [(pc, expandDescriptorHeader[0]!, []), (pc + 3#64, expandDescriptorHeader[1]!, [⟨true, stack, 8⟩]),
    (pc + 11#64, expandDescriptorHeader[2]!, [⟨true, stack + 8#64, 8⟩]),
    (pc + 20#64, expandDescriptorHeader[3]!, [⟨true, stack + 16#64, 8⟩])]

theorem expandHeader_observed (s : Cpu) (live : s.ms = none) :
    blockObservation expandDescriptorHeader s = headerEvents s.rip (s.regs.get .rsp) := by
  simp [blockObservation, expandDescriptorHeader, headerEvents, atBase,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]

def payloadEvents (pc stack seed : Val) : List Event :=
  [(pc, (expandWord 0)[0]!, [⟨false, seed, 8⟩]), (pc + 3#64, (expandWord 0)[1]!, [⟨true, stack + 24#64, 8⟩]),
    (pc + 8#64, (expandWord 1)[0]!, [⟨false, seed + 8#64, 8⟩]),
    (pc + 12#64, (expandWord 1)[1]!, [⟨true, stack + 32#64, 8⟩]),
    (pc + 17#64, (expandWord 2)[0]!, [⟨false, seed + 16#64, 8⟩]),
    (pc + 21#64, (expandWord 2)[1]!, [⟨true, stack + 40#64, 8⟩]),
    (pc + 26#64, (expandWord 3)[0]!, [⟨false, seed + 24#64, 8⟩]),
    (pc + 30#64, (expandWord 3)[1]!, [⟨true, stack + 48#64, 8⟩])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expandPayload_observed (s : Cpu) (live : s.ms = none) :
    blockObservation expandDescriptorPayload s = payloadEvents s.rip (s.regs.get .rsp) (s.regs.get .rsi) := by
  have shape : expandDescriptorPayload = expandWord 0 ++ expandWord 1 ++ expandWord 2 ++ expandWord 3 := rfl
  rw [shape]
  simp (config := {decide := true}) [blockObservation, expandWord, payloadEvents, atBase,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]

def clampEvents (pc dest : Val) : List Event :=
  [(pc, clampLow, [⟨false, dest, 1⟩, ⟨true, dest, 1⟩]),
    (pc + 3#64, clampLastAnd, [⟨false, dest + 31#64, 1⟩, ⟨true, dest + 31#64, 1⟩]),
    (pc + 7#64, clampLastOr, [⟨false, dest + 31#64, 1⟩, ⟨true, dest + 31#64, 1⟩])]

theorem clamp_observed (s : Cpu) (live : s.ms = none) :
    blockObservation expandClamp s = clampEvents s.rip (s.regs.get .rbx) := by
  simp [blockObservation, expandClamp, clampEvents, clampLow, clampLastAnd, clampLastOr, atBase,
    localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc_q, BitVec.add_assoc]

end Crypto.Ed25519.PublicKey.X86_64
