import Proofs.Ed25519PublicKey.ARM64CallerPointCoreFinal
import Proofs.Ed25519PublicKey.ARM64MulRoundResources

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Reference.SHA512Block (Word)

structure MulRoundCaller (root base : Word) (s : Arm64.State) : Prop where
  entry : s.pc = base + 208#64
  live : s.status = .Running
  stack : s.sp = root - 768#64
  stackFits : 1504 ≤ root.toNat
  stackAligned : root &&& 15#64 = 0#64
  rights : PointStackGrants root s
  mulText : (pointMulProgram base).CodeLoaded s.mem
  doubleText : LinkedPointFieldImages .doubling (base + 1008#64) s
  addText : LinkedPointFieldImages .addition (base + 448#64) s
  coefficient : ∀ j : Fin 4, s.mem.canRead ((base + 448#64) + 3080#64 + BitVec.ofNat 64 (j.val * 8)) 8 = true
  byteRights : ∀ j : Fin 32, s.mem.canRead (s.readReg64 .x20 + BitVec.ofNat 64 j.val) 1 = true

private theorem prepareDouble (s : Arm64.State) :
    (mulDoubleSite s).pc = s.pc + 8#64 ∧ (mulDoubleSite s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 = s.pc + 8#64
  rw [BitVec.add_assoc]
  rfl

private theorem prepareAddition (s : Arm64.State) :
    (runDecoded mulAddArgs s).pc = s.pc + 12#64 ∧ (runDecoded mulAddArgs s).status = s.status := by
  refine ⟨?_, rfl⟩
  change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
  rw [BitVec.add_assoc s.pc, BitVec.add_assoc s.pc]
  rfl

private theorem mulRoundStackOffset (root : Word) :
    root - 768#64 = pointStackAddress root 736 := by
  unfold pointStackAddress
  rw [show 1504#64 = 768#64 + 736#64 from rfl, ← BitVec.sub_sub, show BitVec.ofNat 64 736 = 736#64 from rfl,
    BitVec.sub_add_cancel]

private theorem mulRoundAddOffset (root : Word) :
    root - 768#64 + 128#64 = pointStackAddress root 864 := by
  rw [mulRoundStackOffset]
  unfold pointStackAddress
  rw [BitVec.add_assoc]
  rfl

structure CallerMulDoubled (root base : Word) (s : Arm64.State) : Prop where
  site : (mulDoubleSite s).pc = base + 216#64
  siteLive : (mulDoubleSite s).status = .Running
  entered : PointCoreCaller .doubling root (base + 1008#64) (mulDoubleEntry s)
  result : PointCoreCallerResult .doubling (base + 1008#64) (mulDoubleEntry s)
  returned : (mulDoubled s).pc = base + 220#64
  stack : (mulDoubled s).sp = root - 768#64
  path : LinkedPath s (mulDoubled s)

set_option maxRecDepth 8192 in
theorem callerMul_doubles {root base s} (call : MulRoundCaller root base s) : CallerMulDoubled root base s := by
  have args := prepareDouble s
  have sitePC : (mulDoubleSite s).pc = base + 216#64 := by
    rw [args.1, call.entry, BitVec.add_assoc]
    rfl
  have alive := args.2.trans call.live
  have prepared := MulPath.fragment pointMul_decodes.2.2.2.2.2.1 call.entry call.mulText alive
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.point_mul base (mulDoubleSite s)
    216 (1008#64 - 216#64) (by decide) pointMul_decodes.2.2.2.2.2.2.1 sitePC (prepared.keepCode call.mulText) alive
  have direct : [Arm64.Instr.bl (1008#64 - 216#64)].all linkedInstruction = true := by decide +kernel
  have entered : LinkedPath s (mulDoubleEntry s) := prepared.linked.trans (LinkedPath.from branch direct)
  have effect := linkedBranch_effect (mulDoubleSite s) (1008#64 - 216#64)
  have pc : (mulDoubleEntry s).pc = base + 1008#64 := by
    rw [show (mulDoubleEntry s).pc = _ from effect.target, sitePC, BitVec.add_assoc]
    rfl
  have geometry := mulDoubleEntry_geometry s
  have stack := geometry.2.trans call.stack
  have dst := geometry.1.trans (call.stack.trans (mulRoundStackOffset root))
  have enteredCall : PointCoreCaller .doubling root (base + 1008#64) (mulDoubleEntry s) :=
    ⟨pc, effect.status.trans alive, stack, dst, (doubleOperand s).trans geometry.2.symm, nofun,
      call.rights.transport entered, call.doubleText.transport entered, nofun, call.stackFits, call.stackAligned⟩
  have result := pointCore_fromCaller enteredCall
  have returned : (mulDoubled s).pc = base + 220#64 := by
    rw [show (mulDoubled s).pc = _ from result.returns,
      show (mulDoubleEntry s).readReg64 .lr = _ from effect.link, sitePC, BitVec.add_assoc]
    rfl
  exact ⟨sitePC, alive, enteredCall, result, returned, result.stack.trans stack, entered.trans result.path⟩

structure CallerMulAdded (root base : Word) (s : Arm64.State) : Prop where
  site : (mulAddSite s).pc = base + 232#64
  siteLive : (mulAddSite s).status = .Running
  entered : PointCoreCaller .addition root (base + 448#64) (mulAddEntry s)
  result : PointCoreCallerResult .addition (base + 448#64) (mulAddEntry s)
  returned : (mulAdded s).pc = base + 236#64
  stack : (mulAdded s).sp = root - 768#64
  path : LinkedPath s (mulAdded s)

set_option maxRecDepth 8192 in
theorem callerMul_adds {root base s} (call : MulRoundCaller root base s) (doubled : CallerMulDoubled root base s) :
    CallerMulAdded root base s := by
  let before := mulDoubled s
  have args := prepareAddition before
  have sitePC : (mulAddSite s).pc = base + 232#64 := by
    rw [show (mulAddSite s).pc = _ from args.1, doubled.returned, BitVec.add_assoc]
    rfl
  have alive := args.2.trans doubled.result.placement.returned
  obtain ⟨_, prefixRun⟩ := doubled.path
  have text := prefixRun.keepsCode call.mulText
  have prepared := MulPath.fragment pointMul_decodes.2.2.2.2.2.2.2.1 doubled.returned text alive
  have branch := linkedBranch_replays Ed25519PublicKeyImage.ARM64.point_mul base (mulAddSite s)
    232 (448#64 - 232#64) (by decide) pointMul_decodes.2.2.2.2.2.2.2.2.1 sitePC (prepared.keepCode text) alive
  have direct : [Arm64.Instr.bl (448#64 - 232#64)].all linkedInstruction = true := by decide +kernel
  have descended : LinkedPath s (mulAddEntry s) := doubled.path.trans (prepared.linked.trans (LinkedPath.from branch direct))
  obtain ⟨events, ran⟩ := descended
  have path : LinkedPath s (mulAddEntry s) := ⟨events, ran⟩
  have effect := linkedBranch_effect (mulAddSite s) (448#64 - 232#64)
  have pc : (mulAddEntry s).pc = base + 448#64 := by
    rw [show (mulAddEntry s).pc = _ from effect.target, sitePC, BitVec.add_assoc]
    rfl
  have geometry := mulAddEntry_geometry s
  have stack := geometry.2.trans doubled.stack
  have dst := geometry.1.trans ((congrArg (· + 128#64) doubled.stack).trans (mulRoundAddOffset root))
  have inputs : (mulAddEntry s).readReg64 .x1 = before.sp ∧
      (mulAddEntry s).readReg64 .x2 = before.sp + 256#64 := addOperands before
  have enteredCall : PointCoreCaller .addition root (base + 448#64) (mulAddEntry s) :=
    ⟨pc, effect.status.trans alive, stack, dst, inputs.1.trans geometry.2.symm,
      fun _ => inputs.2.trans (congrArg (· + 256#64) geometry.2.symm),
      call.rights.transport path, call.addText.transport path,
      fun _ j => ran.keepsReadable _ _ (call.coefficient j), call.stackFits, call.stackAligned⟩
  have result := pointCore_fromCaller enteredCall
  have returned : (mulAdded s).pc = base + 236#64 := by
    rw [show (mulAdded s).pc = _ from result.returns,
      show (mulAddEntry s).readReg64 .lr = _ from effect.link, sitePC, BitVec.add_assoc]
    rfl
  exact ⟨sitePC, alive, enteredCall, result, returned, result.stack.trans stack, path.trans result.path⟩

end Crypto.Ed25519.PublicKey.ARM64
