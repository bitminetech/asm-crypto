import Proofs.Ed25519PublicKey.X86CallerPointRound
import Proofs.Ed25519PublicKey.X86CallerPointSnapshotReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (address_delta)

private def addAuthority (auth : Authority) (s : Cpu) : Authority :=
  { auth with writable := fun p =>
    auth.writable p ∧ ((p - pointRoundStackFloor s).toNat < 720 ∨
      848 ≤ (p - pointRoundStackFloor s).toNat ∧ (p - pointRoundStackFloor s).toNat < 976) }

private theorem addCode {auth s image base} (source : CodeAuthority image base auth) :
    CodeAuthority image base (addAuthority auth s) :=
  ⟨source.code, fun p x w => source.separate p x w.1⟩

private theorem addImages {windows root auth s} (source : CallerRoundImages windows root auth s) :
    CallerRoundImages windows root (addAuthority auth s) s :=
  ⟨source.pointText, addCode source.pointCode,
    fun op => ⟨(source.cores op).text, addCode (source.cores op).code, (source.cores op).fields,
      fun f => addCode ((source.cores op).fieldCode f)⟩⟩

private theorem addStack {auth s} (source : PointRoundStack auth s) :
    PointRoundCoreStack .addition (addAuthority auth s) s := by
  refine ⟨source.read, ?_, ?_⟩
  · intro j fit
    have grants := source.write j (by omega)
    refine ⟨grants.1, grants.2, Or.inl ?_⟩
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact fit
  · intro j fit
    simp only [roundResultOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    have grants := source.write (848 + j) (by omega)
    refine ⟨grants.1, grants.2, Or.inr ?_⟩
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem addOffset (windows : Bool) (root : Val) :
    imageBase windows root .pointAdd = imageBase windows root .pointMul + roundTargetOffset .addition := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent, roundTargetOffset, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem callerPointAdd_keepsAccumulator {windows root auth s}
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s) (live : s.ms = none)
    (pc : s.rip = imageBase windows root .pointMul + BitVec.ofNat 64 (roundArgumentOffset .addition))
    (coeff : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s)
    (p : Val) (lower : 720 ≤ (p - pointRoundStackFloor s).toNat)
    (upper : (p - pointRoundStackFloor s).toNat < 848) :
    (pointReturned .addition (roundCallEntry .addition s)).mem.read p = s.mem.read p := by
  let scope := addImages images
  let window := addStack mem
  have pushBase : s.regs.get .rsp - 8#64 = pointRoundStackFloor s + BitVec.ofNat 64 712 := by
    simp only [pointRoundStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have push : FieldWriteBytes (addAuthority auth s) (s.regs.get .rsp - 8#64) 8 := by
    intro j fit
    rw [pushBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact window.below (712 + j) (by omega)
  have target : canonical (imageBase windows root .pointMul + roundTargetOffset .addition) = true := by
    rw [← addOffset windows root]
    simpa only [BitVec.add_zero] using ((scope.cores .addition).code.code 0 (by decide +kernel)).1
  have dispatch := callerRoundPointDispatch_fromMemory scope.pointCode scope.pointText pc live push target
  obtain ⟨events, went, _⟩ := mulRoundCall_linkedTracePublic (windows := windows) (base := root) .addition
    dispatch.args dispatch.args dispatch.native dispatch.native live live rfl rfl
  have next := scope.follow (show LinkedPath windows root (addAuthority auth s) s (roundCallEntry .addition s) from ⟨events, went⟩)
  have coefficient : PointRoundCoefficient .addition (imageBase windows root .pointMul) (addAuthority auth s) s :=
    ⟨coeff.bytes, coeff.scratch, coeff.link⟩
  have native := pointRoundCore_fromScopedMemory window live scope.pointCode dispatch (addOffset windows root)
    coefficient (next.cores .addition)
  obtain ⟨_, trace⟩ := native.trace
  exact trace.keepsReadOnly p (by intro write; rcases write.2 with below | result <;> omega)

theorem callerPointAdd_accumulator {windows root auth s}
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s) (live : s.ms = none)
    (pc : s.rip = imageBase windows root .pointMul + BitVec.ofNat 64 (roundArgumentOffset .addition))
    (coeff : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth s)
    (stack : (pointReturned .addition (roundCallEntry .addition s)).regs.get .rsp = s.regs.get .rsp) :
    pointAt (pointReturned .addition (roundCallEntry .addition s))
      ((pointReturned .addition (roundCallEntry .addition s)).regs.get .rsp) = pointAt s (s.regs.get .rsp) := by
  rw [stack]
  apply pointAt_byteEquality
  intro j fit
  have address : s.regs.get .rsp + BitVec.ofNat 64 j =
      pointRoundStackFloor s + BitVec.ofNat 64 (720 + j) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, pointRoundStackFloor, BitVec.sub_add_cancel]
  apply callerPointAdd_keepsAccumulator images mem live pc coeff
  all_goals rw [address, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega

end Crypto.Ed25519.PublicKey.X86_64
