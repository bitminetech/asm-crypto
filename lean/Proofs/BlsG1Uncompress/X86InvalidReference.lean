import Proofs.BlsG1Uncompress.X86InvalidEntryReturn
import Proofs.BlsG1Uncompress.ReferenceAgreement

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (tailAllZero)

/-- The rejected native infinity-tail branch is the same rejection as EthLib's parser. -/
theorem invalid_infinity_reference (s : Cpu)
    (header : (s.mem.readSize .b (s.regs.get .rdi)) &&& 255#64 = 192#64)
    (badTail : tailAllZero (packBytes (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes
      (byteView s.mem) (s.regs.get .rdi))) 1 ≠ true) :
    Crypto.BlsG1Uncompress.reference (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes
      (byteView s.mem) (s.regs.get .rdi)) = none := by
  let input := Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (byteView s.mem) (s.regs.get .rdi)
  have read : s.mem.readSize .b (s.regs.get .rdi) =
      ((byteView s.mem).read8 (s.regs.get .rdi)).zeroExtend 64 := by
    simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.zeroExtend]
  rw [read] at header
  have head : input[0] = 0xc0 := by
    simp only [input, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn,
      BitVec.add_zero]
    have h := header
    simp only [byteView_read] at h ⊢
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_ofBitVec]
    have all : ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
        x.zeroExtend 64 &&& 255#64 = 192#64 → x = 192#8 := by decide +kernel
    exact all (s.mem.read (s.regs.get .rdi)).toFin h
  have compressed : input[0] &&& 0x80 ≠ 0 := by rw [head]; decide
  have infinity : input[0] &&& 0x40 ≠ 0 := by rw [head]; decide
  rw [← Crypto.BlsG1Uncompress.schedule_eq_reference input,
    Crypto.BlsG1Uncompress.schedule_infinity input compressed infinity]
  change tailAllZero (packBytes input) 1 ≠ true at badTail
  simp [badTail]

theorem valid_infinity_reference (s : Cpu)
    (header : (s.mem.readSize .b (s.regs.get .rdi)) &&& 255#64 = 192#64)
    (validTail : tailAllZero (packBytes (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes
      (byteView s.mem) (s.regs.get .rdi))) 1 = true) :
    Crypto.BlsG1Uncompress.reference (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes
      (byteView s.mem) (s.regs.get .rdi)) =
      some ⟨EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus),
        EthLib.Base.ByteOrder.toLE 48 (2 ^ 384 % Crypto.BlsFpNeg.modulus), EthLib.Base.ByteOrder.toLE 48 0⟩ := by
  let input := Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (byteView s.mem) (s.regs.get .rdi)
  have read : s.mem.readSize .b (s.regs.get .rdi) =
      ((byteView s.mem).read8 (s.regs.get .rdi)).zeroExtend 64 := by
    simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.zeroExtend]
  rw [read] at header
  have head : input[0] = 0xc0 := by
    simp only [input, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn, BitVec.add_zero]
    have h := header
    simp only [byteView_read] at h ⊢
    apply UInt8.toBitVec_inj.mp
    simp only [UInt8.toBitVec_ofBitVec]
    have all : ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
        x.zeroExtend 64 &&& 255#64 = 192#64 → x = 192#8 := by decide +kernel
    exact all (s.mem.read (s.regs.get .rdi)).toFin h
  have compressed : input[0] &&& 0x80 ≠ 0 := by rw [head]; decide
  have infinity : input[0] &&& 0x40 ≠ 0 := by rw [head]; decide
  rw [← Crypto.BlsG1Uncompress.schedule_eq_reference input,
    Crypto.BlsG1Uncompress.schedule_infinity input compressed infinity]
  change tailAllZero (packBytes input) 1 = true at validTail
  simp only [head, validTail, and_self, if_true]

end Crypto.BlsG1Uncompress.X86_64
