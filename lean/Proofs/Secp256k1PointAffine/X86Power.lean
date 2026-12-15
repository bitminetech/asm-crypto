import Proofs.Secp256k1PointAffine.X86Linked
import Proofs.Secp256k1PointAffine.Arithmetic
import Proofs.Secp256k1ModPow.X86Result
import Proofs.Secp256k1ModPow.X86PublicCall

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope KeepsBorrowed)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.ModPow.X86_64 (initialModulus initialBase initialExp constants input exponentInput
  destination returnSlot scopeAt stack)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def childAuthority (parent : Authority) (scope : BorrowScope) : Authority where
  readable p := parent.readable p ∧ scope.protected p
  writable p := parent.writable p ∧ scope.exclusive p
  executable p := parent.executable p ∧ scope.protected p

theorem child_scoped (parent : Authority) (scope : BorrowScope) : ScopedAuthority scope (childAuthority parent scope) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

set_option maxHeartbeats 6500000
set_option maxRecDepth 17000

def powerAuthority (base : Val) (s : Cpu) (authority : Authority) : Authority :=
  childAuthority authority (scopeAt (powerBase base) s)

theorem widen {base : Val} {a : Authority} {scope : BorrowScope} {s t : Cpu} {events}
    (run : LinkedReplay (family base) (childAuthority a scope) s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before out image instr tail data live fetched form seen grants _ ih =>
    refine .step (family := family base) (r := image) live fetched form seen ?_ ih
    refine ⟨fun p allowed => ⟨(grants.1 p allowed).1, (grants.1 p allowed).2.1⟩, ?_⟩
    intro action found p bytes
    obtain ⟨canon, permit⟩ := grants.2 action found p bytes
    refine ⟨canon, ?_⟩
    cases writing : action.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at permit ⊢
    all_goals exact permit.1

theorem read_power_result {base : Val} (c : Crypto.Secp256k1.ModPow.X86_64.Invocation base) (z : Nat)
    (modulus : initialModulus c.cpu = prime) (initial : initialBase c.cpu = z)
    (power : initialExp c.cpu = exponent) :
    (readLimbs c.returned.mem (destination c.cpu).base).value =
      Crypto.P256.ModPow.referenceValue prime z exponent := by
  have modulusFit : initialModulus c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (constants c.cpu).base).value_lt
  have inputFit : initialBase c.cpu < 256 ^ 32 := (readLimbs c.cpu.mem (input c.cpu).base).value_lt
  have exponentFit : initialExp c.cpu < 256 ^ 32 :=
    (readLimbs c.cpu.mem (exponentInput c.cpu).base).value_lt
  have actual := congrArg ofLE (c.final_bytes (KeepsBorrowed.refl _ _))
  have fits : (readLimbs c.returned.mem (destination c.cpu).base).value < 256 ^ 32 := (readLimbs c.returned.mem (destination c.cpu).base).value_lt
  have resultFit : Crypto.P256.ModPow.referenceValue prime z exponent < 256 ^ 32 := by
    unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.encodeMont
    exact (Nat.mod_lt _ (by decide : 0 < prime)).trans (by decide +kernel)
  rw [Crypto.Secp256k1.ModPow.X86_64.Invocation.expected, Crypto.P256.ModPow.referenceBytes] at actual
  simp only [ofLE_toLE, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt modulusFit, Nat.mod_eq_of_lt inputFit,
    Nat.mod_eq_of_lt exponentFit] at actual
  simpa only [modulus, initial, power, Nat.mod_eq_of_lt resultFit] using actual

structure Powered (s t : Cpu) (z : Nat) : Prop where
  value : (readLimbs t.mem (destination s).base).value = Crypto.P256.ModPow.referenceValue prime z exponent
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
    (modulus : initialModulus c.cpu = prime) (initial : initialBase c.cpu = z)
    (power : initialExp c.cpu = exponent) :
    LinkedReplay (family base) authority c.cpu c.trace c.returned ∧ Powered c.cpu c.returned z := by
  have path := embed_power (base := base) c.execution
  rw [permitted] at path
  exact ⟨widen path, read_power_result c z modulus initial power, c.final_stack,
    c.final_saved 0, c.final_saved 1, c.final_saved 5, c.final_pc, c.returns.live, c.final_frame,
    c.final_saved 2, c.final_saved 3, c.final_saved 4⟩

end Crypto.Secp256k1.PointAffine.X86_64
