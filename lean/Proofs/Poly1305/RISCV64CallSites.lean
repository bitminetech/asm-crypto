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
  | .macInit => ⟨0x30, 144#64⟩
  | .macFull => ⟨0x44, 492#64⟩
  | .macTail => ⟨0x88, 424#64⟩
  | .macEmit => ⟨0x90, 656#64⟩
  | .sealKey => ⟨0x4a, 502#64⟩
  | .sealInit => ⟨0x52, 1854#64⟩
  | .sealCipher => ⟨0x70, 1440#64⟩
  | .sealAad => ⟨0x88, 2168#64⟩
  | .sealData => ⟨0x9a, 2150#64⟩
  | .sealLengths => ⟨0xb4, 2124#64⟩
  | .sealEmit => ⟨0xbc, 2356#64⟩
  | .openKey => ⟨0x54, 220#64⟩
  | .openInit => ⟨0x5c, 1572#64⟩
  | .openAad => ⟨0x7a, 1910#64⟩
  | .openData => ⟨0x8c, 1892#64⟩
  | .openLengths => ⟨0xa6, 1866#64⟩
  | .openEmit => ⟨0xae, 2098#64⟩
  | .openCipher => ⟨0xf4, 1036#64⟩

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
