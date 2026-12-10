import Proofs.BlsG1Uncompress.ARMLocalMemory

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice stackRegion_slice)

def signFrame (s : State) : Region := regionSlice (frame s) 816 320

structure SignGeometry (origin entry : State) : Prop where
  source : Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion entry = yArea origin
  destination : Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion entry = signArea origin
  stack : Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion entry = signFrame origin

theorem sign_geometry {base : Address} {origin s : State}
    (cur : Cursor base origin s CallSite.sign.start) : SignGeometry origin (entered .sign s) := by
  have call := entered_effect .sign base s cur.pc
  constructor
  · change (⟨(entered .sign s).readReg64 .x0, 48⟩ : Region) = _
    rw [call.first]
    change (⟨s.sp + 48#64, 48⟩ : Region) = ⟨(yArea origin).base, 48⟩
    rw [cur.stack, y_base]
  · change (⟨(entered .sign s).readReg64 .x1, 8⟩ : Region) = _
    rw [call.second]
    change (⟨s.sp + 192#64, 8⟩ : Region) = ⟨(signArea origin).base, 8⟩
    rw [cur.stack, sign_base]
  · rw [Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion, call.stack, cur.stack, workingStack,
      BitVec.sub_sub, signFrame, frame, stackRegion_slice _ _ _ _ (by decide)]
    rfl

theorem sign_pointer_alignment {base : Address} (c : Invocation base) (off : Address)
    (offAligned : off.toNat % 8 = 0) : (workingStack c.cpu + off).toNat % 8 = 0 := by
  have h := congrArg BitVec.toNat (working_aligned c)
  change (workingStack c.cpu).toNat &&& (2^4 - 1) = 0 at h
  rw [Nat.and_two_pow_sub_one_eq_mod] at h
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, offAligned]
  have aligned : (workingStack c.cpu).toNat % 8 = 0 := by omega
  rw [aligned]

theorem sign_y_aligned {base : Address} (c : Invocation base) : (yArea c.cpu).base.toNat % 8 = 0 := by
  rw [y_base]
  exact sign_pointer_alignment c 48 (by decide)

theorem sign_out_aligned {base : Address} (c : Invocation base) : (signArea c.cpu).base.toNat % 8 = 0 := by
  rw [sign_base]
  exact sign_pointer_alignment c 192 (by decide)

end Crypto.BlsG1Uncompress.ARM64
