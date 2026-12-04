import Proofs.AES128GHASH.RISCV64.StoreBE
import Proofs.ChaCha20.KernelBV

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr Memory CPU Reg)

private theorem top_byte (value : Addr) :
    (encodedOctet value 0).zeroExtend 64 = value >>> 56 := by
  unfold encodedOctet
  simp only [Nat.mul_zero, Nat.sub_zero, BitVec.zeroExtend_eq_setWidth]
  bv_kernel

private theorem suffix_byte (value : Addr) (i : Nat) (within : i < 7) :
    ((value >>> (56 - 8 * i)) <<< 8) ||| (encodedOctet value (i + 1)).zeroExtend 64 =
      value >>> (56 - 8 * (i + 1)) := by
  interval_cases i <;>
    unfold encodedOctet <;>
    simp only [BitVec.zeroExtend_eq_setWidth, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] <;>
    bv_kernel

theorem read_be_written (m : Memory) (base : Addr) (value : Addr) (n : Nat) (fits : n < 8)
    (each : ∀ i ≤ n, m.read8 (base + BitVec.ofNat 64 i) = encodedOctet value i) :
    readBE m base n = value >>> (56 - 8 * n) := by
  induction n with
  | zero =>
    unfold readBE loadByte
    have read := each 0 (by decide)
    change m.read8 (base + 0#64) = _ at read
    rw [BitVec.add_zero] at read
    rw [read, top_byte]
  | succ n ih =>
    rw [readBE, ih (by omega) (fun i hi => each i (by omega))]
    unfold loadByte
    rw [each (n + 1) (by omega)]
    exact suffix_byte value n (by omega)

theorem store_be_readback (s : CPU) (source base temp : Reg) (off : Addr)
    (tempNonzero : temp ≠ 0#5) (src : source ≠ temp) (ptr : base ≠ temp) :
    readBE (runDecoded (storeOctets source base temp off 8) s).mem (s.reg base + off) 7 =
      s.reg source := by
  have stored := store_octets_effect s source base temp off 8 (by decide) tempNonzero src ptr
  have h := read_be_written _ (s.reg base + off) (s.reg source) 7 (by decide)
    (fun i hi => stored.bytes i (by omega))
  exact h.trans (by simp)

#print axioms store_be_readback
end AES128GHASH.RV64
