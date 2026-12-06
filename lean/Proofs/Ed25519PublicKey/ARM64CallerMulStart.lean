import Proofs.Ed25519PublicKey.ARM64CallerMulLoop

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

structure CallerMulText (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  multiplier : (pointMulProgram (base + 2384#64)).CodeLoaded s.mem
  double : LinkedPointFieldImages .doubling (base + 2384#64 + 1008#64) s
  add : LinkedPointFieldImages .addition (base + 2384#64 + 448#64) s

structure CallerMulStart (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  entry : CallerPointEntry windows base s
  grants : PointStartGrants (publicKeyMultiplyEntry windows s)
  placement : MulEntryPlacement (base + 2384#64) (publicKeyMultiplyEntry windows s)
  path : LinkedPath s (mulEntered (publicKeyMultiplyEntry windows s))
  loop : MulRoundCaller s.sp (base + 2384#64) (mulEntered (publicKeyMultiplyEntry windows s))
  counter : (mulEntered (publicKeyMultiplyEntry windows s)).readReg64 .x21 = 255#64
  output : (mulEntered (publicKeyMultiplyEntry windows s)).readReg64 .x19 = s.sp - 224#64

private theorem indexPC (s : Arm64.State) : (runDecoded mulIndexCode s).pc = s.pc + 4#64 := rfl

private theorem mulEnteredPC (s : Arm64.State) (base : Word) (pc : (mulNeutral s).pc = base + 204#64) :
    (mulEntered s).pc = base + 208#64 := by
  have cursor : (mulEntered s).pc = (mulNeutral s).pc + 4#64 := indexPC (mulNeutral s)
  rw [cursor, pc, BitVec.add_assoc]
  rfl

private theorem mulInputAddresses {windows : Bool} {base : Word} {s : Arm64.State}
    (entry : CallerPointEntry windows base s) :
    (publicKeyMultiplyEntry windows s).readReg64 .x0 = s.sp - 224#64 ∧
      (publicKeyMultiplyEntry windows s).readReg64 .x1 = s.sp - 288#64 := by
  have args := publicKeyMultiply_arguments windows s
  have before := args.2.2.2.2.1.symm.trans entry.entrySP
  refine ⟨?_, args.2.1.trans before⟩
  rw [args.1, before, show 288#64 = 224#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem publicKey_mulStartFromEntry {windows : Bool} {base : Word} {s : Arm64.State}
    (call : PublicKeyEntryCall windows base s) (entry : CallerPointEntry windows base s)
    (text : CallerMulText windows base s)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (readCoefficient : ∀ j : Fin 4, s.mem.canRead (base + 5928#64 + BitVec.ofNat 64 (j.val * 8)) 8 = true) :
    CallerMulStart windows base s := by
  let m := publicKeyMultiplyEntry windows s
  obtain ⟨place, grants⟩ := publicKey_pointStartFromEntry call entry text.multiplier readBase
  have path := entry.path.trans (mulEntry_replays (base + 2384#64) m place).linked
  obtain ⟨events, ran⟩ := path
  have path : LinkedPath s (mulEntered m) := ⟨events, ran⟩
  have args := mulInputAddresses entry
  have geom := mulEntered_geometry m grants.frame grants.table grants.neutral
  have sp : (mulEntered m).sp = s.sp - 768#64 := by
    rw [geom.1, entry.entrySP, BitVec.sub_sub]
    rfl
  have bytes : ∀ j : Fin 32, (mulEntered m).mem.canRead ((mulEntered m).readReg64 .x20 + BitVec.ofNat 64 j.val) 1 = true := by
    intro j
    rw [geom.2.2, args.2, inStack s.sp 288 1216 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    apply ran.keepsReadable
    have grant := publicKey_stackGrants windows s call.available call.read call.stable call.write (1216 + j.val) 1
      (by have := j.isLt; omega)
    cases windows <;> exact grant.1
  have stackGrants : PointStackGrants s.sp (mulEntered m) := by
    intro off fits
    have grant := publicKey_stackGrants windows s call.available call.read call.stable call.write off 8 fits
    have rights : s.mem.canRead (pointStackAddress s.sp off) 8 = true ∧ s.mem.canWrite (pointStackAddress s.sp off) 8 = true := by
      cases windows <;> exact grant
    exact ⟨ran.keepsReadable _ _ rights.1, ran.keepsWritable _ _ rights.2⟩
  have coefficient : ∀ j : Fin 4,
      (mulEntered m).mem.canRead ((base + 2384#64 + 448#64) + 3096#64 + BitVec.ofNat 64 (j.val * 8)) 8 = true := by
    intro j
    rw [BitVec.add_assoc base 2384#64, BitVec.add_assoc base]
    exact ran.keepsReadable _ _ (readCoefficient j)
  have loop : MulRoundCaller s.sp (base + 2384#64) (mulEntered m) :=
    ⟨mulEnteredPC m _ place.neutralPC, place.enteredLive, sp, call.available, beq_iff_eq.mp call.aligned,
      stackGrants, ran.keepsCode text.multiplier, text.double.transport path, text.add.transport path, coefficient, bytes⟩
  exact ⟨entry, grants, place, path, loop, (mulIndex_effect (mulNeutral m)).2.2.1, geom.2.1.trans args.1⟩

end Crypto.Ed25519.PublicKey.ARM64
