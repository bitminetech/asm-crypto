import Proofs.BlsFp2Sqrt.X86CallPath
import Proofs.BlsFpPow.X86Equal

namespace Crypto.BlsFp2Sqrt.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFp2SignBit.X86_64 (childAuthority)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fp)

private theorem bytes_value (w : Words) : ofLE (BlsFpPow.X86_64.bytes w) = w.value := by
  rw [BlsFpPow.X86_64.bytes, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem fromFp_bound (a : Fp) : fromFp a < 256 ^ 48 :=
  Nat.lt_trans a.lt (by decide)

private theorem power_value {base : Val} {child : BlsFpPow.X86_64.Invocation (powerAt base)} {out : Cpu}
    (h : BlsFpPow.X86_64.Result child out) :
    (readLimbs out.mem (BlsFpPow.X86_64.outputArea child.cpu).base).value =
      fromFp (Fp.powNat (toFp (readLimbs child.cpu.mem (BlsFpPow.X86_64.baseArea child.cpu).base).value)
        child.exponentWords.value) := by
  have decode := congrArg ofLE h.value
  unfold BlsFpPow.X86_64.resultBytes BlsFpPow.reference BlsFpPow.exponentValue at decode
  rw [bytes_value, ofLE_toLE, Nat.mod_eq_of_lt (fromFp_bound _)] at decode
  rw [BlsFpPow.X86_64.inputBytes, BlsFpPow.X86_64.exponentBytes, bytes_value, bytes_value] at decode
  exact decode

structure PowerResult (entry out : Cpu) (exponent : Nat) : Prop where
  value : (readLimbs out.mem (BlsFpPow.X86_64.outputArea entry).base).value =
    fromFp (Fp.powNat (toFp (readLimbs entry.mem (BlsFpPow.X86_64.baseArea entry).base).value) exponent)
  returns : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  platform : platformState out = platformState entry
  frame : ∀ p, ¬(BlsFpPow.X86_64.frame entry).Contains p → ¬(BlsFpPow.X86_64.outputArea entry).Contains p →
    out.mem.read p = entry.mem.read p

theorem powers_pair {base : Val} (c d : BlsFpPow.X86_64.Invocation (powerAt base)) {authC authD : Authority}
    (left : c.authority = childAuthority authC (BlsFpPow.X86_64.scope (powerAt base) c.cpu))
    (right : d.authority = childAuthority authD (BlsFpPow.X86_64.scope (powerAt base) d.cpu))
    (same : BlsFpPow.X86_64.SamePublic c d) :
    ∃ outC outD events, events.length ≤ BlsFpPow.X86_64.instructionBound ∧
      LinkedReplay (family base) authC c.cpu events outC ∧ LinkedReplay (family base) authD d.cpu events outD ∧
      PowerResult c.cpu outC c.exponentWords.value ∧ PowerResult d.cpu outD d.exponentWords.value := by
  obtain ⟨outC, outD, events, bound, runC, runD, valueC, valueD⟩ := BlsFpPow.X86_64.paired same
  rw [left] at runC
  rw [right] at runD
  have pathC := lift_power runC
  have pathD := lift_power runD
  exact ⟨outC, outD, events, bound, lift_authority pathC, lift_authority pathD,
    ⟨power_value valueC, valueC.pc, valueC.stack, valueC.live, valueC.saves, valueC.platform,
      fun p stack output => pathC.keeps_unwritable p (fun h => h.2.elim stack output)⟩,
    ⟨power_value valueD, valueD.pc, valueD.stack, valueD.live, valueD.saves, valueD.platform,
      fun p stack output => pathD.keeps_unwritable p (fun h => h.2.elim stack output)⟩⟩

end Crypto.BlsFp2Sqrt.X86_64
