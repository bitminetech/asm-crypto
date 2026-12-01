import Proofs.Poly1305.CallTable
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU)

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
  | .chaCha20 => Crypto.ChaCha20.RISCV64.blockInstructions ++ Crypto.ChaCha20.RISCV64.xorInstructions
  | .chaCha20Xor => Crypto.ChaCha20.RISCV64.xorInstructions

def routineAddress (base : Word) (routine : CallRoutine) : Word :=
  base + BitVec.ofNat 64 (routineOffset routine)

def encoding : CallLabel → CallEncoding
  | .macInit => ⟨0x30, 128#64⟩
  | .macFull => ⟨0x3e, 482#64⟩
  | .macTail => ⟨0x7e, 418#64⟩
  | .macEmit => ⟨0x86, 634#64⟩
  | .sealKey => ⟨0x48, 456#64⟩
  | .sealInit => ⟨0x50, 1760#64⟩
  | .sealCipher => ⟨0x68, 1384#64⟩
  | .sealAad => ⟨0x7a, 2086#64⟩
  | .sealData => ⟨0x86, 2074#64⟩
  | .sealLengths => ⟨0x9a, 2054#64⟩
  | .sealEmit => ⟨0xa2, 2270#64⟩
  | .openKey => ⟨0x52, 190#64⟩
  | .openInit => ⟨0x5a, 1494#64⟩
  | .openAad => ⟨0x72, 1838#64⟩
  | .openData => ⟨0x7e, 1826#64⟩
  | .openLengths => ⟨0x92, 1806#64⟩
  | .openEmit => ⟨0x9a, 2022#64⟩
  | .openCipher => ⟨0xda, 1014#64⟩

def callInstruction (label : CallLabel) : Op :=
  .core (.core (.jal 1#5 (encoding label).displacement))

theorem binding (label : CallLabel) :
    (encoding label).offset < 2 ^ 64 ∧
    decodeAt (routineInstructions label.caller) (encoding label).offset = some (callInstruction label) ∧
    BitVec.ofNat 64 (routineOffset label.caller) +
      (BitVec.ofNat 64 (encoding label).offset + (encoding label).displacement) =
        BitVec.ofNat 64 (routineOffset label.callee) := by
  cases label <;> decide +kernel

def callPC (base : Word) (label : CallLabel) : Word :=
  routineAddress base label.caller + BitVec.ofNat 64 (encoding label).offset

def resume (base : Word) (label : CallLabel) : Word := callPC base label + 4#64

theorem checked_call {base : Word} (label : CallLabel) (s : CPU)
    (pc : s.pc = callPC base label) (code : loaded (routineInstructions label.caller) (routineAddress base label.caller) s) :
    fetch (routineInstructions label.caller) (routineAddress base label.caller) s = some (callInstruction label) ∧
      (callInstruction label).step s = {s.put 1#5 (resume base label) with pc := routineAddress base label.callee} := by
  refine ⟨fetch_loaded code pc (binding label).1 (binding label).2.1, ?_⟩
  have dest : s.pc + (encoding label).displacement = routineAddress base label.callee := by
    rw [pc, callPC, routineAddress, routineAddress, BitVec.add_assoc, BitVec.add_assoc, (binding label).2.2]
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + (encoding label).displacement} = _
  rw [dest, pc]
  rfl

end Crypto.Poly1305.RISCV64
