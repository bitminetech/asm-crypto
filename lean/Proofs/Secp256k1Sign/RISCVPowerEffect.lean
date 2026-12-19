import Proofs.Secp256k1PointAffine.RISCVPowerInvocation
import Proofs.Secp256k1Sign.Arithmetic

namespace Crypto.Secp256k1.PointAffine.RISCV64.SignOrder
open Crypto.Secp256k1.Sign (order)

open Crypto.RISCV64 (Addr CPU BorrowAgreement)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModAdd.ARM64 (wordAt)
open Crypto.Secp256k1.ModPow.RISCV64 (Invocation initialModulus initialBase initialExponent configuration input
  exponentInput destination scopeAt)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register view_pc restricted_read64)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

theorem read_power_result {base : Addr} (c : Invocation base) (z : Nat)
    (modulus : initialModulus c.cpu = order) (initial : initialBase c.cpu = z)
    (power : initialExponent c.cpu = (order - 2)) :
    (readLimbs c.returned.mem (destination c.cpu).base).value =
      Crypto.P256.ModPow.referenceValue order z (order - 2) := by
  have modulusFit : initialModulus c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (configuration c.cpu).base).value_lt
  have inputFit : initialBase c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (input c.cpu).base).value_lt
  have exponentFit : initialExponent c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (exponentInput c.cpu).base).value_lt
  have actual := congrArg ofLE (c.result_bytes (BorrowAgreement.refl _ _))
  have fits : (readLimbs c.returned.mem (destination c.cpu).base).value < 256 ^ 32 := (readLimbs c.returned.mem (destination c.cpu).base).value_lt
  have resultFit : Crypto.P256.ModPow.referenceValue order z (order - 2) < 256 ^ 32 := by
    unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact (Nat.mod_lt _ (by decide : 0 < order)).trans (by decide +kernel)
  rw [Invocation.expected, Crypto.P256.ModPow.referenceBytes] at actual
  simp only [ofLE_toLE, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt modulusFit, Nat.mod_eq_of_lt inputFit,
    Nat.mod_eq_of_lt exponentFit] at actual
  simpa only [modulus, initial, power, Nat.mod_eq_of_lt resultFit] using actual

structure Powered (base : Addr) (s t : CPU) (z : Nat) : Prop where
  value : (readLimbs t.mem (destination s).base).value = Crypto.P256.ModPow.referenceValue order z (order - 2)
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  input : t.reg 18#5 = s.reg 18#5
  modulus : t.reg 21#5 = s.reg 21#5
  pc : t.pc = s.reg 1#5
  memory : ∀ p, ¬(scopeAt (powerBase base) s).exclusive p → t.mem.cells p = s.mem.cells p
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem execute_power {base : Addr} (s : CPU) (c : Invocation (powerBase base)) (z : Nat)
    (entry : c.cpu = powerView base s)
    (modulus : initialModulus c.cpu = order) (initial : initialBase c.cpu = z)
    (power : initialExponent c.cpu = (order - 2)) :
    ∃ t, Replay (imagesAt base) s c.trace t ∧ Powered base s t z := by
  obtain ⟨t, path, result, outside⟩ := restore_power_view c.execution s entry
  have value := read_power_result c z modulus initial power
  have stable := c.restored
  have stk := stable.1
  have out := stable.2.2 2
  have src := stable.2.2 3
  have pool := stable.2.2 6
  have r19 := stable.2.2 4
  have r20 := stable.2.2 5
  have r22 := stable.2.2 7
  have r23 := stable.2.2 8
  have r24 := stable.2.2 9
  have r25 := stable.2.2 10
  have r26 := stable.2.2 11
  have r27 := stable.2.2 12
  have ret := stable.2.1
  rw [entry, result] at value stk out src pool ret r19 r20 r22 r23 r24 r25 r26 r27
  refine ⟨t, embed_power path, ?_, ?_, ?_, ?_, ?_, ?_, outside, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [destination, powerView, view_register, view_limbs] using value
  · simpa only [powerView, view_register] using stk
  · simpa only [powerView, view_register] using out
  · simpa only [powerView, view_register] using src
  · simpa only [powerView, view_register] using pool
  · simpa only [powerView, view_pc, view_register] using ret
  · simpa only [powerView, view_register] using r19
  · simpa only [powerView, view_register] using r20
  · simpa only [powerView, view_register] using r22
  · simpa only [powerView, view_register] using r23
  · simpa only [powerView, view_register] using r24
  · simpa only [powerView, view_register] using r25
  · simpa only [powerView, view_register] using r26
  · simpa only [powerView, view_register] using r27

end Crypto.Secp256k1.PointAffine.RISCV64.SignOrder
