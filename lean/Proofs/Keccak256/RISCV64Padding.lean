import Proofs.Keccak256.RISCV64RoundExecution
import Proofs.ARM64.ImportedTailCopy

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.ARM64.Imported (read8_write8)

def paddingCode : List Op :=
  [.core (.scalar ⟨.add 30#5 29#5 6#5, 4⟩),
   .core (.scalar ⟨.load .byte 31#5 30#5 0#64, 4⟩),
   .xorImmediate 31#5 31#5 1#64,
   .core (.scalar ⟨.store .byte 31#5 30#5 0#64, 4⟩),
   .core (.scalar ⟨.load .byte 31#5 29#5 135#64, 4⟩),
   .xorImmediate 31#5 31#5 128#64,
   .core (.scalar ⟨.store .byte 31#5 29#5 135#64, 4⟩),
   .core (.scalar ⟨.add 7#5 0#5 29#5, 2⟩),
   .core (.scalar ⟨.addi 6#5 0#5 136#64, 4⟩),
   .core (.scalar ⟨.store .double 6#5 2#5 408#64, 2⟩),
   .core (.scalar ⟨.addi 30#5 0#5 1#64, 2⟩),
   .core (.scalar ⟨.store .double 30#5 2#5 416#64, 2⟩)]

theorem paddingCode_decoded :
    [0x62, 0x66, 0x6a, 0x6e, 0x72, 0x76, 0x7a, 0x7e, 0x80, 0x84, 0x86, 0x88].map decodeAt =
      paddingCode.map some := by decide +kernel

def paddingBytes (mem : Arm64.Memory) (buffer : Addr) (length : Nat) : Arm64.Memory :=
  let first := buffer + BitVec.ofNat 64 length
  let last := buffer + 135#64
  let marked := mem.write8 first (mem.read8 first ^^^ 1#8)
  marked.write8 last (marked.read8 last ^^^ 128#8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem padding_effect (base : Addr) (cpu : CPU) (length : Nat)
    (pc : cpu.pc = base + 0x62#64) (size : cpu.reg 6#5 = BitVec.ofNat 64 length) :
    let out := runRoundCode paddingCode cpu
    let frame := cpu.reg 2#5
    let buffer := cpu.reg 29#5
    out.pc = base + 0x8a#64 ∧
    out.reg 2#5 = frame ∧ out.reg 7#5 = buffer ∧ out.reg 28#5 = cpu.reg 28#5 ∧
    out.mem = ((paddingBytes cpu.mem buffer length).write64
      (frame + 408#64) 136#64).write64 (frame + 416#64) 1#64 := by
  have marker (byte : BitVec 8) (mask : Addr) :
      (byte.zeroExtend 64 ^^^ mask).setWidth 8 = byte ^^^ mask.setWidth 8 := by
    rw [BitVec.setWidth_xor]
    simp
  simp (config := { decide := true }) [runRoundCode, paddingCode, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    paddingBytes, marker, pc, size, BitVec.add_assoc]

theorem paddingBytes_read (mem : Arm64.Memory) (buffer : Addr) {length i : Nat}
    (fits : length < 136) (inside : i < 136) :
    (paddingBytes mem buffer length).read8 (buffer + BitVec.ofNat 64 i) =
      mem.read8 (buffer + BitVec.ofNat 64 i) ^^^
      (if i = length then 1#8 else 0#8) ^^^ (if i = 135 then 128#8 else 0#8) := by
  have inject {j : Nat} (small : j < 136) :
      buffer + BitVec.ofNat 64 i = buffer + BitVec.ofNat 64 j ↔ i = j := by
    rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : j < 2^64)]
  unfold paddingBytes
  have last : buffer + BitVec.ofNat 64 i = buffer + 135#64 ↔ i = 135 := inject (by decide)
  by_cases final : i = 135
  · subst i
    rw [read8_write8, if_pos rfl, read8_write8]
    by_cases same : 135 = length
    · subst length
      simp
    · rw [if_neg ((inject fits).not.mpr same), if_neg same, if_pos rfl, BitVec.xor_zero]
  · rw [read8_write8, if_neg (last.not.mpr final), if_neg final, read8_write8]
    by_cases same : i = length
    · subst i
      simp
    · rw [if_neg ((inject fits).not.mpr same), if_neg same, BitVec.xor_zero, BitVec.xor_zero]

end Crypto.Keccak256.RISCV64
