import Proofs.BlsG1Uncompress.RISCVSignAfterExtended
import Proofs.BlsG1Uncompress.RISCVSqrtDispatch

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpSignBit.RISCV64.StandardCall (canonicalBase)

theorem sqrt_reference_canonical {x y : Nat} (found : Crypto.BlsFpSqrt.reference x = some y) : y < Crypto.BlsFpNeg.modulus := by
  unfold Crypto.BlsFpSqrt.reference at found
  cases h : (EthLib.Cryptography.Bls.Fp.sqrt (Crypto.BlsFp6Mul.toFp x)).toOption with
  | none => simp [h] at found
  | some value =>
    simp only [h, Option.map_some, Option.some.injEq] at found
    rw [← found]
    exact Crypto.BlsFpSqrt.fromFp_canonical value

theorem sqrt_success_sign_after {base : Addr} {s t readyS readyT : CPU}
    {seen : List (List Access)} {polyChildren scalarChildren : List (List (Array UInt8) × Addr)}
    (signMember : (Crypto.BlsFpSignBit.Standard.riscvInstructions, signStandardTarget base) ∈ polyChildren)
    (canonicalMember : (Crypto.BlsFpCanonical.Standard.riscvInstructions, canonicalBase (signStandardTarget base)) ∈ polyChildren)
    (mulMember : (Crypto.BlsFpMul.Standard.riscvInstructions,
      Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (canonicalBase (signStandardTarget base))) ∈ polyChildren)
    (runS : ExtendedReplay base polyChildren scalarChildren s seen readyS)
    (runT : ExtendedReplay base polyChildren scalarChildren t seen readyT)
    (pcS : readyS.pc = sqrtStandardResume base) (pcT : readyT.pc = sqrtStandardResume base)
    (goodS : readyS.reg 10#5 = 0#64) (goodT : readyT.reg 10#5 = 0#64)
    (stackS : readyS.reg 2#5 = s.reg 2#5) (stackT : readyT.reg 2#5 = t.reg 2#5)
    (sameStack : s.reg 2#5 = t.reg 2#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (resS : SignStandardResources base s) (resT : SignStandardResources base t)
    (xS yS xT yT : Nat)
    (rootS : Crypto.BlsFpSqrt.reference xS = some yS) (rootT : Crypto.BlsFpSqrt.reference xT = some yT)
    (valueS : (readLimbs readyS.mem (s.reg 2#5 + 48#64)).value = yS)
    (valueT : (readLimbs readyT.mem (t.reg 2#5 + 48#64)).value = yT) :
    ∃ events outS outT,
      events.length ≤ seen.length + 5300 ∧ ExtendedReplay base polyChildren scalarChildren s events outS ∧
      ExtendedReplay base polyChildren scalarChildren t events outT ∧
      outS.mem.read64 (s.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (readLimbs readyS.mem (s.reg 2#5 + 48#64)).bytes ∧
      outT.mem.read64 (t.reg 2#5 + 192#64) = Crypto.BlsFpSignBit.reference (readLimbs readyT.mem (t.reg 2#5 + 48#64)).bytes ∧
      (readLimbs outS.mem (s.reg 2#5 + 48#64)).value = yS ∧
      (readLimbs outT.mem (t.reg 2#5 + 48#64)).value = yT ∧
      outS.reg 10#5 = 0#64 ∧ outT.reg 10#5 = 0#64 ∧
      outS.pc = signStandardResume base ∧ outT.pc = signStandardResume base ∧
      outS.reg 2#5 = s.reg 2#5 ∧ outT.reg 2#5 = t.reg 2#5 ∧
      outS.reg 18#5 = readyS.reg 18#5 ∧ outT.reg 18#5 = readyT.reg 18#5 ∧
      outS.reg 19#5 = readyS.reg 19#5 ∧ outT.reg 19#5 = readyT.reg 19#5 ∧
      readLimbs outS.mem (s.reg 2#5) = readLimbs readyS.mem (s.reg 2#5) ∧
      readLimbs outT.mem (t.reg 2#5) = readLimbs readyT.mem (t.reg 2#5) := by
  obtain ⟨front, nextS, nextT, frontLen, pathS, pathT, _, accepted, spS, spT, memS, memT, ptrS, ptrT, headS, headT⟩ :=
    sqrt_dispatch_after runS runT pcS pcT (goodS.trans goodT.symm) stackS stackT imageS imageT entryS entryT
  obtain ⟨posS, posT⟩ := accepted goodS
  have boundS : (readLimbs nextS.mem (nextS.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [spS, memS, valueS]
    exact sqrt_reference_canonical rootS
  have boundT : (readLimbs nextT.mem (nextT.reg 2#5 + 48#64)).value < Crypto.BlsFpNeg.modulus := by
    rw [spT, memT, valueT]
    exact sqrt_reference_canonical rootT
  obtain ⟨events, outS, outT, eventsLen, rs, rt, vs, vt, keepS, keepT, cs, ct, ps, pt, ss, st, finalPtrS, finalPtrT, finalHeadS, finalHeadT, xFrameS, xFrameT⟩ :=
    sign_after_extended signMember canonicalMember mulMember pathS pathT posS posT imageS imageT entryS entryT
      spS spT sameStack resS resT boundS boundT
  rw [memS] at xFrameS
  rw [memT] at xFrameT
  rw [memS] at vs
  rw [memT] at vt
  rw [memS] at keepS
  rw [memT] at keepT
  exact ⟨events, outS, outT, (by omega), rs, rt, vs, vt, (congrArg (·.value) keepS).trans valueS,
    (congrArg (·.value) keepT).trans valueT, cs, ct, ps, pt, ss, st, finalPtrS.trans ptrS, finalPtrT.trans ptrT, finalHeadS.trans headS, finalHeadT.trans headT, xFrameS, xFrameT⟩

end Crypto.BlsG1Uncompress.RISCV64
