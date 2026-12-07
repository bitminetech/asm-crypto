import Proofs.Ed25519PublicKey.ARM64ReboundPointLiterals
import Proofs.Ed25519PublicKey.ARM64ReboundResult
import Proofs.Ed25519PublicKey.ARM64ReboundEncodeTrace
import Proofs.Ed25519PublicKey.ARM64ReboundEpilogueTrace

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.PublicKey (CallerGeometry reference basePoint linkedTwiceCoefficient)
open Crypto.Baseline (BorrowScope Region)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ARM64.Imported (InstructionObservation)

structure RootArithmeticMemory (windows : Bool) (base : Word) (scope : BorrowScope) (s : Arm64.State) : Prop where
  root : RootOpenMemory base s
  geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1)
  permissions : ScopedPermissions scope s.mem
  point : RootPointAccess base s
  stack : (⟨s.sp - 1504#64, 1504⟩ : Region).Valid
  baseExcluded : ∀ j : Fin 128, ¬scope.exclusive (base + 6160#64 + BitVec.ofNat 64 j.val)
  baseSeparate : ∀ j : Fin 128, ¬(⟨s.sp - 1504#64, 1504⟩ : Region).Contains
    (base + 6160#64 + BitVec.ofNat 64 j.val)
  baseLoaded : (pointAt s (base + 6160#64)).point = basePoint
  coefficientExcluded : ∀ j : Fin 32, ¬scope.exclusive (base + 5928#64 + BitVec.ofNat 64 j.val)
  coefficientLoaded : fieldAt s (base + 5928#64) = linkedTwiceCoefficient
  encoderCode : (encodeProgram (base + 3792#64)).CodeLoaded s.mem
  powerText : PowerLoopText (base + 3792#64 + 976#64) s
  powerTable : PowerLoopTable (base + 5864#64) s
  powerExcluded : ∀ j : Fin 32, ¬scope.exclusive (base + 5864#64 + BitVec.ofNat 64 j.val)
  multiplication : (fieldProgram .mul (base + 3792#64 + 1296#64)).CodeLoaded s.mem
  freeze : (freezeProgram (base + 3792#64 + 1168#64)).CodeLoaded s.mem
  writeOutput : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (i.val * 8)) 8 = true
  restore : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def reboundEncoded (base : Word) (expanded : Arm64.State) : Arm64.State :=
  encodeReturned (base + 3792#64) (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded)))

structure PreparedArithmetic (base : Word) (s expanded : Arm64.State) (seed : Vector UInt8 32) : Prop where
  multiply : MulPublicInvocation (base + 2384#64) (rootMultiplyEntry expanded)
  mulSP : (mulReturned (rootMultiplyEntry expanded)).sp = s.sp - 288#64
  mulPC : (mulReturned (rootMultiplyEntry expanded)).pc = base + 64#64
  mulLive : (mulReturned (rootMultiplyEntry expanded)).status = .Running
  mulCode : (publicKeyProgram base).CodeLoaded (mulReturned (rootMultiplyEntry expanded)).mem
  encode : EncoderPublicInvocation (base + 3792#64) (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded)))
  encSP : (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))).sp = s.sp - 288#64
  encSource : (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))).readReg64 .x1 = s.sp - 224#64
  encDst : (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))).readReg64 .x0 = s.readReg64 .x1
  encLink : (rootEncodeEntry (mulReturned (rootMultiplyEntry expanded))).readReg64 .lr = base + 76#64
  restored : PublicKeySavedFrame s (markPublicKeyResult (reboundEncoded base expanded))
  encodedPC : (reboundEncoded base expanded).pc = base + 76#64
  encodedLive : (reboundEncoded base expanded).status = .Running
  encodedCode : (publicKeyProgram base).CodeLoaded (reboundEncoded base expanded).mem
  publicKey : fieldAt (reboundEncoded base expanded) (s.readReg64 .x1) = reference seed

private theorem readyMultiply {base : Word} {s expanded : Arm64.State}
    (mem : RootPointMemory base s expanded) (finished : ReboundMulFinish base s expanded) :
    MulPublicInvocation (base + 2384#64) (rootMultiplyEntry expanded) :=
  ⟨finished.placement, mem.grants.frame, mem.grants.table, mem.grants.neutral, finished.resources,
    finished.tail, finished.abi.returns⟩

private theorem readyEncode {base : Word} {s multiplied : Arm64.State}
    (a : RootEncodeStart base s multiplied) (p : RootPowerEntry base s multiplied)
    (b : RootPowerFinish base s multiplied) (c : RootEncoderFinish base s multiplied)
    (ret : (encodeReturned (base + 3792#64) (rootEncodeEntry multiplied)).pc = base + 76#64) :
    EncoderPublicInvocation (base + 3792#64) (rootEncodeEntry multiplied) :=
  ⟨c.place, p.encoderFrame, ⟨b.placement, p.seedFrame, p.seed, b.reference,
      b.abi.returns⟩, reboundEncoderBindings a p b c, c.restore, ret.trans a.link.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
theorem reboundPrepareArithmetic {windows : Bool} {base : Word} {s expanded : Arm64.State}
    {scope : BorrowScope} {seed : Vector UInt8 32} (mem : RootArithmeticMemory windows base scope s)
    (point : PointStart base s expanded seed) (kept : KeepsRootSave s.sp (rootExpandEntry s) expanded) :
    PreparedArithmetic base s expanded seed := by
  let m := rootMultiplyEntry expanded
  let multiplied := mulReturned m
  let enc := rootEncodeEntry multiplied
  let eb := base + 3792#64
  have rights := reboundPointMemory point mem.point
  have begin := reboundMul_start point rights
  have mul := reboundMul_finish point rights begin
  have encoderEntry := root_toEncode mem.root point mul
  have dst : enc.readReg64 .x0 = s.readReg64 .x1 :=
    encoderEntry.destination.trans ((mul.abi.registers ⟨2, by decide⟩).trans point.destination)
  have powerEntry := reboundPowerEntry encoderEntry mem.point.space mem.point.aligned mem.point.rights mem.encoderCode
  have pstart := reboundPowerStart powerEntry mem.powerText mem.powerTable mem.permissions
    mem.powerExcluded mem.point.space mem.point.aligned
  have pfinish := reboundPowerFinish pstart mem.powerText mem.permissions mem.powerExcluded
  have write (i : Fin 4) : s.mem.canWrite (enc.readReg64 .x0 + BitVec.ofNat 64 (i.val * 8)) 8 = true :=
    Eq.mpr (congrArg (fun a : Word => s.mem.canWrite (a + BitVec.ofNat 64 (i.val * 8)) 8 = true) dst) (mem.writeOutput i)
  have encoded := reboundEncoderFinish encoderEntry powerEntry pfinish mem.point.rights mem.point.space
    mem.point.aligned mem.encoderCode mem.multiplication mem.freeze write
  have back := reboundEncoderReturn mem.geometry encoderEntry powerEntry pfinish encoded dst
  have frame := reboundRootFrame mem.root mem.geometry kept point rights mul encoderEntry powerEntry pfinish
    encoded dst mem.restore
  have basePoint := reboundBasePoint point rights mem.permissions mem.stack mem.baseExcluded mem.baseSeparate mem.baseLoaded
  have coefficients := reboundCoefficients point mul mem.permissions mem.coefficientExcluded mem.coefficientLoaded
  have ref := reboundNative_reference point rights mul basePoint.1 basePoint.2 coefficients
    encoderEntry powerEntry pfinish encoded dst
  obtain ⟨_, multipliedRun⟩ := mul.path
  obtain ⟨_, encodedRun⟩ := encoded.path
  exact ⟨readyMultiply rights mul, mul.abi.stack.trans point.stack, mul.abi.returns.trans point.returnPC,
    mul.abi.status.trans point.live, multipliedRun.keepsCode mem.root.image, readyEncode encoderEntry powerEntry pfinish
      encoded back.1, encoderEntry.stack, encoderEntry.source, dst, encoderEntry.link, frame, back.1, encoded.place.returned,
    encodedRun.keepsCode mem.root.image, ref⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
