import Proofs.BlsG1Uncompress.X86CallerFiniteFinish
import Proofs.BlsG1Uncompress.RISCVFiniteReference
import Proofs.BlsG1Uncompress.RISCVAddReference
import Proofs.BlsG1Uncompress.RISCVCubeReference

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (referenceValue referenceBytes)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

theorem caller_header_octet {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s) :
    (callerHeaderState s).regs.get .r12 = (callerEncoded s)[0].toBitVec.zeroExtend 64 := by
  rw [caller_header_word res]
  simp only [callerEncoded, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn,
    show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, Crypto.X86_64.byteView_read, UInt8.toBitVec_ofBitVec]
  simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.zeroExtend]

theorem caller_compression_bit {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s)
    (compressed : (callerHeaderState s).regs.get .r12 &&& 128#64 ≠ 0#64) :
    (callerEncoded s)[0] &&& 0x80 ≠ 0 := by
  rw [caller_header_octet res] at compressed
  intro clear
  have octet := congrArg UInt8.toBitVec clear
  rw [UInt8.toBitVec_and] at octet
  change _ &&& 128#8 = 0#8 at octet
  have widen (b : BitVec 8) (h : b &&& 128#8 = 0#8) : b.zeroExtend 64 &&& 128#64 = 0#64 := by
    have all : ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
        x &&& 128#8 = 0#8 → x.zeroExtend 64 &&& 128#64 = 0#64 := by decide +kernel
    exact all b.toFin h
  exact compressed (widen _ octet)

theorem caller_finite_bit {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s)
    (finite : (callerHeaderState s).regs.get .r12 &&& 64#64 = 0#64) :
    (callerEncoded s)[0] &&& 0x40 = 0 := by
  rw [caller_header_octet res] at finite
  apply UInt8.toBitVec_inj.mp
  rw [UInt8.toBitVec_and]
  change _ &&& 64#8 = 0#8
  have narrow (b : BitVec 8) (h : b.zeroExtend 64 &&& 64#64 = 0#64) : b &&& 64#8 = 0#8 := by
    have all : ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
        x.zeroExtend 64 &&& 64#64 = 0#64 → x &&& 64#8 = 0#8 := by decide +kernel
    exact all b.toFin h
  exact narrow _ finite

theorem caller_requested_sign {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s) :
    ((callerHeaderState s).regs.get .r12 >>> (5 : Nat)) &&& 1#64 =
      BitVec.ofNat 64 (decide ((callerEncoded s)[0] &&& 0x20 ≠ 0)).toNat := by
  rw [caller_header_octet res]
  have bit (b : BitVec 8) :
      (b.zeroExtend 64 >>> (5 : Nat)) &&& 1#64 = if b &&& 32#8 = 0#8 then 0#64 else 1#64 := by
    have all : ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
        (x.zeroExtend 64 >>> (5 : Nat)) &&& 1#64 = if x &&& 32#8 = 0#8 then 0#64 else 1#64 := by decide +kernel
    exact all b.toFin
  rw [bit]
  by_cases clear : (callerEncoded s)[0] &&& 0x20 = 0
  · have h := congrArg UInt8.toBitVec clear
    simp [UInt8.toBitVec_and] at h
    change (callerEncoded s)[0].toBitVec &&& 32#8 = 0#8 at h
    simp [clear, h]
  · have h : (callerEncoded s)[0].toBitVec &&& 32#8 ≠ 0#8 := by
      intro eq
      apply clear
      apply UInt8.toBitVec_inj.mp
      simpa only [UInt8.toBitVec_and] using eq
    simp [clear, h]

theorem caller_parsed_bytes {s : Cpu}
    (valid : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded s) < modulus) :
    Crypto.BlsFpFromBytes.reference (maskedCallerEncoded s) = some (toLE 48 (callerX s)) :=
  Crypto.BlsFpFromBytes.reference_valid _ valid

private theorem value_at_width (n : Nat) (bound : n < modulus) :
    ofLE (toLE 48 n) = n := by
  rw [ofLE_toLE, Nat.mod_eq_of_lt (bound.trans (by decide +kernel : modulus < 256 ^ 48))]

theorem caller_rhs_reference (s : Cpu) : ofLE (rhs (toLE 48 (callerX s))) = callerRhs (callerX s) := by
  rw [RISCV64.standard_rhs_formula]
  unfold referenceBytes
  rw [value_at_width _ (caller_x_bound s)]
  have canonical (a b : Nat) : ofLE (toLE 48 (referenceValue a b)) = referenceValue a b :=
    value_at_width _ (Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive)
  rw [canonical, canonical]
  have four : (ARM64.imageLiteralWords .four).value = 4 * 2 ^ 384 % modulus := by decide +kernel
  unfold callerRhs
  rw [four]

theorem caller_finite_reference {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s)
    (compressed : (callerHeaderState s).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState s).regs.get .r12 &&& 64#64 = 0#64) :
    reference (callerEncoded s) = (Crypto.BlsFpFromBytes.reference (maskedCallerEncoded s)).bind
      (fun x => (Crypto.BlsFpSqrt.reference (ofLE (rhs x))).map (RISCV64.finitePoint (callerEncoded s) x)) :=
  RISCV64.finite_input_reference _ (caller_compression_bit res compressed) (caller_finite_bit res finite)

theorem caller_finite_success_reference {fast : Bool} {base : Val} {rights : Authority} {s : Cpu} {n : Nat}
    (res : CallerResources fast base rights s)
    (compressed : (callerHeaderState s).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState s).regs.get .r12 &&& 64#64 = 0#64)
    (valid : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded s) < modulus)
    (root : callerRoot s = some n) :
    reference (callerEncoded s) = some (RISCV64.finitePoint (callerEncoded s) (toLE 48 (callerX s)) n) := by
  rw [caller_finite_reference res compressed finite, caller_parsed_bytes valid, Option.bind_some,
    caller_rhs_reference]
  change (callerRoot s).map _ = _
  rw [root, Option.map_some]

end Crypto.BlsG1Uncompress.X86_64

