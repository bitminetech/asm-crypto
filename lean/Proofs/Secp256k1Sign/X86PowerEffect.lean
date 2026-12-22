import Proofs.Secp256k1PointAffine.X86PowerInvocation
import Proofs.Secp256k1Sign.Arithmetic

namespace Crypto.Secp256k1.PointAffine.X86_64.SignOrder
open Crypto.Secp256k1.Sign (order)

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.ModPow.X86_64 (initialModulus initialBase initialExp constants input exponentInput
  destination returnSlot scopeAt stack)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

theorem read_power_result {base : Val} (c : Crypto.Secp256k1.ModPow.X86_64.Invocation base) (z : Nat)
    (modulus : initialModulus c.cpu = order) (initial : initialBase c.cpu = z)
    (power : initialExp c.cpu = (order - 2)) :
    (readLimbs c.returned.mem (destination c.cpu).base).value =
      Crypto.P256.ModPow.referenceValue order z (order - 2) := by
  have modulusFit : initialModulus c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (constants c.cpu).base).value_lt
  have inputFit : initialBase c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (input c.cpu).base).value_lt
  have exponentFit : initialExp c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (exponentInput c.cpu).base).value_lt
  have actual := congrArg ofLE (c.final_bytes (KeepsBorrowed.refl _ _))
  have fits : (readLimbs c.returned.mem (destination c.cpu).base).value < 256 ^ 32 := (readLimbs c.returned.mem (destination c.cpu).base).value_lt
  have resultFit : Crypto.P256.ModPow.referenceValue order z (order - 2) < 256 ^ 32 := by
    unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact (Nat.mod_lt _ (by decide : 0 < order)).trans (by decide +kernel)
  rw [Crypto.Secp256k1.ModPow.X86_64.Invocation.expected, Crypto.P256.ModPow.referenceBytes] at actual
  simp only [ofLE_toLE, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt modulusFit, Nat.mod_eq_of_lt inputFit,
    Nat.mod_eq_of_lt exponentFit] at actual
  simpa only [modulus, initial, power, Nat.mod_eq_of_lt resultFit] using actual

structure Powered (s t : Cpu) (z : Nat) : Prop where
  value : (readLimbs t.mem (destination s).base).value = Crypto.P256.ModPow.referenceValue order z (order - 2)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  output : t.regs.get .rbx = s.regs.get .rbx
  input : t.regs.get .rbp = s.regs.get .rbp
  modulus : t.regs.get .r15 = s.regs.get .r15
  pc : t.rip = s.mem.readSize .q (returnSlot s).base
  live : t.ms = none
  memory : ∀ p, ¬(Crypto.Secp256k1.ModPow.X86_64.stack s).Contains p → ¬(destination s).Contains p → t.mem.read p = s.mem.read p
  r12 : t.regs.get .r12 = s.regs.get .r12
  r13 : t.regs.get .r13 = s.regs.get .r13
  r14 : t.regs.get .r14 = s.regs.get .r14

theorem execute_power {base : Val} (c : Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base))
    (authority : Authority) (z : Nat) (permitted : c.authority = powerAuthority base c.cpu authority)
    (modulus : initialModulus c.cpu = order) (initial : initialBase c.cpu = z)
    (power : initialExp c.cpu = (order - 2)) :
    LinkedReplay (family base) authority c.cpu c.trace c.returned ∧ Powered c.cpu c.returned z := by
  have path := embed_power (base := base) c.execution
  rw [permitted] at path
  exact ⟨widen path, read_power_result c z modulus initial power, c.final_stack,
    c.final_saved 0, c.final_saved 1, c.final_saved 5, c.final_pc, c.returns.live, c.final_frame,
    c.final_saved 2, c.final_saved 3, c.final_saved 4⟩

end Crypto.Secp256k1.PointAffine.X86_64.SignOrder
