import Proofs.BlsFp2Sqrt.RISCVReadAuthority
import Proofs.BlsFp2Sqrt.RISCVScalarPair

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul (toFp fromFp)
open Crypto.BlsFp6Mul.RISCV64 (view_mem view_register)
open EthLib.Cryptography.Bls (Fp)

private theorem literal_value {base : Addr} {c : Invocation base} {s : CPU} {j : Fin 4}
    (location : PowerAt c s j) (ctx : Context c s) :
    (powerInvocation location ctx).exponentWords.value = BlsFpSqrt.exponent := by
  unfold BlsFpPow.RISCV64.Standard.Invocation.exponentWords
  change (readLimbs (powerView base s).mem (BlsFpPow.RISCV64.Standard.exponentArea s).base).value = _
  rw [powerView, view_mem, BlsFpInverse.RISCV64.Standard.keeps_values, location.exponent]
  exact ctx.sqrt_exponent

private theorem slot_same {base : Addr} {c d : Invocation base} (pub : SamePublic c d) (j : Fin 4) :
    slot c.cpu j = slot d.cpu j := operand_public pub (.work j)

private theorem power_public {base : Addr} {c d : Invocation base} (pub : SamePublic c d)
    {s t : CPU} {j : Fin 4} (a : PowerAt c s j) (b : PowerAt d t j) (hs : Context c s) (ht : Context d t)
    (link : s.reg 1#5 = t.reg 1#5) : BlsFpPow.RISCV64.Standard.SamePublic (powerInvocation a hs) (powerInvocation b ht) := by
  have left : s.reg 10#5 = t.reg 10#5 := congrArg Region.base (a.source.trans ((slot_same pub _).trans b.source.symm))
  have right : s.reg 12#5 = t.reg 12#5 := congrArg Region.base (a.result.trans ((slot_same pub _).trans b.result.symm))
  have exponent : s.reg 11#5 = t.reg 11#5 := congrArg Region.base (a.exponent.trans b.exponent.symm)
  have stack : s.reg 2#5 = t.reg 2#5 := by
    rw [a.work, b.work, work_address, work_address, pub.stack]
  exact ⟨stack, left, right, exponent, (literal_value a hs).trans (literal_value b ht).symm, link⟩

structure SqrtPowerResult {base : Addr} (c : Invocation base) (j : Fin 4) (s out : CPU) : Prop where
  result : PowerResult s out BlsFpSqrt.exponent
  output : (readLimbs out.mem (slot c.cpu j).base).value =
    fromFp (Fp.powNat (toFp (readLimbs s.mem (slot c.cpu 1).base).value) BlsFpSqrt.exponent)
  pointers : Pointers c out
  context : Context c out

private theorem finish_power {base : Addr} {c : Invocation base} {s out : CPU} {j : Fin 4}
    {events : List (List Access)} (a : PowerAt c s j) (p : Pointers c s) (hs : Context c s)
    (run : BlsFpPow.RISCV64.Standard.Native (powerAt base) s events out) (result : PowerResult s out BlsFpSqrt.exponent) :
    SqrtPowerResult c j s out := by
  have value := result.value
  rw [a.result, a.source] at value
  have ptr : Pointers c out :=
    ⟨result.stack.trans p.work, (result.saved 3).trans p.input,
      (result.saved 2).trans p.output, (result.saved 6).trans p.exponent⟩
  have restored := hs.advance_child result.permission (power_keeps_read run)
    (fun addr shared => result.frame addr
      (fun hit => c.separated addr (.inl (pow_frame_inside c addr (power_frame a ▸ hit))) shared)
      (fun hit => c.separated addr (.inl (slot_inside c j (a.result ▸ hit))) shared))
  exact ⟨result, value, ptr, restored⟩

set_option maxRecDepth 18000 in
theorem sqrt_power_pair {base : Addr} {c d : Invocation base} (pub : SamePublic c d)
    {s t : CPU} {j : Fin 4} (a : PowerAt c s j) (b : PowerAt d t j)
    (ptrS : Pointers c s) (ptrT : Pointers d t) (hs : Context c s) (ht : Context d t)
    (link : s.reg 1#5 = t.reg 1#5) :
    ∃ x y events, events.length ≤ BlsFpPow.RISCV64.Standard.instructionBound ∧
      Native c s events x ∧ Native d t events y ∧ SqrtPowerResult c j s x ∧ SqrtPowerResult d j t y := by
  obtain ⟨x, y, trace, bound, runS, runT, resS, resT⟩ :=
    powers_pair (powerInvocation a hs) (powerInvocation b ht) rfl rfl (power_public pub a b hs ht link)
  rw [literal_value a hs] at resS
  rw [literal_value b ht] at resT
  exact ⟨x, y, trace, bound, .power hs.scopePermissions runS, .power ht.scopePermissions runT,
    finish_power a ptrS hs runS resS, finish_power b ptrT ht runT resT⟩

end Crypto.BlsFp2Sqrt.RISCV64
