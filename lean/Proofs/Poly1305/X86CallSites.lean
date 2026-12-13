import Proofs.Poly1305.CallTable
import Proofs.Poly1305.X86Replay
import X86.Theorems

namespace Crypto.Poly1305.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def routineOffset : CallRoutine → Nat
  | .initialize => initOffset
  | .absorb => blocksOffset
  | .emit => emitOffset
  | .authenticate => macOffset
  | .seal => encryptOffset
  | .openPacket => decryptOffset
  | .chaCha20 => chachaBlockOffset
  | .chaCha20Xor => chachaXorOffset

def routineInstructions : CallRoutine → List (Array UInt8)
  | .initialize => initInstructions
  | .absorb => blocksInstructions
  | .emit => emitInstructions
  | .authenticate => macInstructions
  | .seal => encryptInstructions
  | .openPacket => decryptInstructions
  | .chaCha20 => Crypto.ChaCha20.X86_64.blockInstructions
  | .chaCha20Xor => Crypto.ChaCha20.X86_64.xorInstructions

def routineAddress (base : Word) (routine : CallRoutine) : Word :=
  base + BitVec.ofNat 64 (routineOffset routine)

def encoding : CallLabel → CallEncoding
  | .macInit => ⟨0x25, 166#64⟩
  | .macFull => ⟨0x4a, 225#64⟩
  | .macTail => ⟨0xac, 127#64⟩
  | .macEmit => ⟨0xb7, 452#64⟩
  | .sealKey => ⟨0x4c, 687#64⟩
  | .sealInit => ⟨0x5a, 1409#64⟩
  | .sealCipher => ⟨0x79, 1026#64⟩
  | .sealAad => ⟨0xab, 1424#64⟩
  | .sealData => ⟨0xd1, 1386#64⟩
  | .sealLengths => ⟨0x10f, 1324#64⟩
  | .sealEmit => ⟨0x121, 1642#64⟩
  | .openKey => ⟨0x5b, 304#64⟩
  | .openInit => ⟨0x69, 1026#64⟩
  | .openAad => ⟨0x9f, 1068#64⟩
  | .openData => ⟨0xc5, 1030#64⟩
  | .openLengths => ⟨0x103, 968#64⟩
  | .openEmit => ⟨0x115, 1286#64⟩
  | .openCipher => ⟨0x160, 427#64⟩

def callInstruction (label : CallLabel) : Instr :=
  ⟨.call (.rel (encoding label).displacement), 5⟩

theorem binding (label : CallLabel) :
    (encoding label).offset < 2 ^ 64 ∧
    decodeAt (routineInstructions label.caller) (encoding label).offset = some (callInstruction label) ∧
    BitVec.ofNat 64 (routineOffset label.caller) +
      (BitVec.ofNat 64 ((encoding label).offset + 5) + (encoding label).displacement) =
        BitVec.ofNat 64 (routineOffset label.callee) := by
  cases label <;> decide +kernel

def callPC (base : Word) (label : CallLabel) : Word :=
  routineAddress base label.caller + BitVec.ofNat 64 (encoding label).offset

def resume (base : Word) (label : CallLabel) : Word := callPC base label + 5#64

theorem checked_call {base : Word} (label : CallLabel) (s : Cpu)
    (pc : s.rip = callPC base label) (code : loaded (routineInstructions label.caller) (routineAddress base label.caller) s)
    (live : s.ms = none) (target : canonical (routineAddress base label.callee) = true) :
    fetch (routineInstructions label.caller) (routineAddress base label.caller) s = some (callInstruction label) ∧
      step (callInstruction label) s = { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume base label)
        regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
        rip := routineAddress base label.callee } := by
  refine ⟨fetch_loaded code pc (binding label).1 (binding label).2.1, ?_⟩
  have dest : s.rip + 5#64 + (encoding label).displacement = routineAddress base label.callee := by
    have placement := (binding label).2.2
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at placement
    simp only [pc, callPC, routineAddress, BitVec.add_assoc, placement]
  unfold callInstruction
  rw [step_call_rel _ live (by rw [dest]; exact target), dest, pc]
  rfl

end Crypto.Poly1305.X86_64
