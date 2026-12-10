import Proofs.BlsG1InSubgroup.ARMScalarStage
import Proofs.BlsG1InSubgroup.ARMScalarMemory

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.BlsG1Double (decode onCurve readPoint)
open Crypto.BlsG1Mul.ARM64.Standard (EntryCode inputPoint scalarValue outerStack)
open EthLib.Cryptography.Bls (blsX)

structure ScalarAuthority (base : Word) (initial current : State) : Prop where
  memory : ScalarMemory base initial current
  loaded : (wrapperImageAt base (.scalar .wrapper)).CodeLoaded current.mem
  code : EntryCode (scalarBase base) current
  stackAligned : current.spAligned = true
  scalar : (Crypto.P256.ModAdd.ARM64.readLimbs current.mem (scalarLiteral base).base).value = blsX

private theorem scalar_code_transport {base : Word} {s t : State}
    (sameMem : t.mem = s.mem) (sameSP : t.sp = s.sp)
    (code : EntryCode (scalarBase base) s) :
    EntryCode (scalarBase base) t := by
  have stack : outerStack t = outerStack s := by
    unfold outerStack; rw [sameSP]
  exact ⟨fun i => by rw [sameMem]; exact code.doubleLoaded i,
    code.doubleValid, fun i => stack.symm ▸ code.doubleAway i, code.doublePoolValid,
    fun i => stack.symm ▸ code.doublePoolAway i, fun i a h => by rw [sameMem]; exact code.doublePoolRead i a h,
    fun i => by rw [sameMem]; exact code.doubleModulus i, by rw [sameMem]; exact code.doubleInverse,
    fun i => by rw [sameMem]; exact code.addLoaded i, code.addValid,
    fun i => stack.symm ▸ code.addAway i, code.addPoolValid,
    fun i => stack.symm ▸ code.addPoolAway i, fun i a h => by rw [sameMem]; exact code.addPoolRead i a h,
    fun i => by rw [sameMem]; exact code.addModulus i, by rw [sameMem]; exact code.addInverse,
    code.oneValid, stack.symm ▸ code.oneAway,
    fun a h => by rw [sameMem]; exact code.oneRead a h, by rw [sameMem]; exact code.one⟩

private theorem scalar_destination_alignment {again : Bool} {base : Word} {s t : State}
    (entry : ScalarEntered again base s t) (aligned : s.spAligned = true) :
    (t.readReg64 .x2).toNat % 8 = 0 := by
  have h : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
  have val := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at val
  change s.sp.toNat &&& (2^4-1) = 0 at val
  rw [Nat.and_two_pow_sub_one_eq_mod] at val
  have stack := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_iff_mod_eq_zero.mpr val))
  rw [entry.dst]
  cases again
  · change (s.sp + 144#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, stack]
    decide
  · simpa using stack

theorem scalar_invocation {again : Bool} {base : Word} {initial current entered : State}
    (authority : ScalarAuthority base initial current) (entry : ScalarEntered again base current entered)
    (position : current.sp = initial.sp - 432#64) (source : current.readReg64 .x19 = initial.readReg64 .x0)
    (live : current.status = .Running)
    (canonical : BlsG1Neg.Valid (readPoint current.mem (if again then current.sp + 144 else current.readReg64 .x19)))
    (curve : onCurve (decode (readPoint current.mem (if again then current.sp + 144 else current.readReg64 .x19)))) :
    ScalarInvocation base entered := by
  have aligned : entered.spAligned = true := by
    change ((entered.sp &&& 15#64) == 0#64) = true
    rw [entry.sp]
    exact authority.stackAligned
  refine ⟨entry.pc, by rw [entry.mem]; exact authority.loaded, entry.status.trans live, aligned,
    scalar_memory position source entry authority.memory (scalar_destination_alignment entry authority.stackAligned),
    scalar_code_transport entry.mem entry.sp authority.code, ?_, ?_, ?_⟩
  · rw [entry.mem, entry.src]; exact canonical
  · rwa [inputPoint, entry.mem, entry.src]
  · have ⟨_, _, literal⟩ := scalar_placement position entry
    have address := congrArg Crypto.Baseline.Region.base literal
    change entered.readReg64 .x1 = (scalarLiteral base).base at address
    rw [scalarValue, entry.mem, address]
    exact authority.scalar

end Crypto.BlsG1InSubgroup.ARM64
