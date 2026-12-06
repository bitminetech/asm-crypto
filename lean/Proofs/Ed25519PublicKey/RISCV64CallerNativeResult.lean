import Proofs.Ed25519PublicKey.RISCV64CallerTopReturn

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (wordOffset SeedWrapperCallInputs)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion reference linkedBasePoint)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.X25519.Invert (exponentWord)

structure PublicKeyCallerMemory (s : CPU) : Prop where
  init : CallerSHAInitialization s
  geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)
  rights : ScopedPermissions (publicKeyScope s) s.mem
  stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true
  output : EncodeDestination s (s.reg 11#5)
  update : CallerText Crypto.SHA512SeedImage.RISCV64.update (s.pc - 2768#64) 208 s
  final : CallerText Crypto.SHA512SeedImage.RISCV64.final (s.pc - 2560#64) 310 s
  blocks : CallerText Crypto.SHA512SeedImage.RISCV64.blocks (s.pc - 2240#64) 1536 s
  table : RAMWindow (s.pc - 704#64) 640
  tableRead : ∀ i < 80, s.mem.canRead (s.pc - 704#64 + wordOffset i) 8 = true
  constants : ∀ i : Fin 80,
    s.mem.read64 ((literalRegion .rvLinux s.pc .roundConstants).base + wordOffset i.val) = roundConstant i
  point : CallerText pointMulInstructions (s.pc + 2752#64) 386 s
  pointImages : CallerPointImages s
  basePointRAM : RAMWindow (s.pc + 6448#64) 128
  basePointAligned : (s.pc + 6448#64).toNat % 8 = 0
  basePointRead : ∀ i < 16, s.mem.canRead (s.pc + 6448#64 + wordOffset i) 8 = true
  basePointValue : pointAt s (s.pc + 6448#64) = linkedBasePoint
  encoder : CallerEncoderImages s
  exponent : ∀ i : Fin 4, s.mem.read64 (s.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val

def PublicKeyCallerReplay (s : CPU) (seed : Vector UInt8 32) : Prop :=
  ∃ (place : PublicKeyPlacement s) (read : PublicKeyReadPlacement s seed),
    PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s) ∧
    PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s) ∧
    PointCoreABI (publicKeyEncodeEntry s) (publicKeyEncoded s) ∧
    BorrowedPhase (publicKeyScope s).protected s (publicKeyReturned s)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem publicKeyCaller_replay {s : CPU} {seed : Vector UInt8 32}
    (entry : PublicKeyCallerMemory s)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    PublicKeyCallerReplay s seed := by
  let caller := entry.init.expand.entry
  let wrapped := publicKeySHA_wrapperMemory s seed entry.init caller entry.init.pcAligned
    entry.geometry entry.rights bytes entry.update entry.stackRead entry.final entry.blocks entry.table
    entry.tableRead entry.constants
  let dispatch := publicKeyMultiply_dispatch entry.init entry.geometry entry.rights bytes wrapped entry.stackRead entry.point
  have expanded := publicKeyExpand_abiFromCaller entry.init entry.geometry bytes wrapped
  have admitted := publicKeyPointEntry_memory entry.init dispatch entry.basePointRAM entry.basePointAligned entry.basePointRead
  obtain ⟨mulPath, rounds, snapshot, output, mulAbi, multiply⟩ :=
    publicKeyPointMul_fromCaller entry.init dispatch admitted expanded entry.geometry entry.rights
      entry.stackRead entry.point entry.pointImages
  let d := publicKeyEncoder_dispatch caller entry.encoder entry.output entry.stackRead expanded mulAbi multiply entry.rights
  have encoderRights := entry.rights.preserved d.path.permissions
  obtain ⟨encodePath, encoded, _, xEven, yEven, layout⟩ := callerEncode_fromMemory d.memory encoderRights
  have geom := callerEncodeBounds d entry.geometry
  let enc := publicKeyEncodeEntry s
  have pEven : (encodePowerEntry enc).pc.toNat % 2 = 0 := encodePowerEntry_pcEven enc d.memory.even
  have returnEven : (enc.reg 1#5).toNat % 2 = 0 := by
    rw [show enc.reg 1#5 = _ from d.ret]
    exact forwardEven s.pc 62 caller.pcEven (by decide)
  have encodeAbi := callerEncoder_abi enc layout geom pEven xEven yEven returnEven
  have final := publicKeyTopReturn_fromCaller caller d encodeAbi encoded entry.stackRead entry.rights
  have table := callerPowerTable d entry.geometry entry.rights (encoderOperands_fromFlow enc layout) entry.exponent
  let encodeRef := callerEncoder_reference enc d.memory.even layout geom table xEven yEven
  have pointRead := publicKey_basePointPlacementFromPath s dispatch.path expanded entry.geometry entry.rights entry.basePointValue
  let mulRef := publicKey_mulOperandPlacement s snapshot rounds pointRead expanded
  let read := boundOperands_readPlacement s seed dispatch.inputs mulRef output encodeRef expanded mulAbi
  let bundle : PublicKeyPlacement s := ⟨dispatch.setup, dispatch.expand, dispatch.multiply, d.call, final.placement,
    dispatch.expansion, mulPath, encodePath⟩
  exact ⟨bundle, read, expanded, mulAbi, encodeAbi, final.path⟩

set_option maxRecDepth 8192 in
theorem publicKeyCaller_nativeBytes {s : CPU} {seed : Vector UInt8 32}
    (entry : PublicKeyCallerMemory s)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (m : Machine) (board : ScalarBoard m) (start : StateAgrees m s) :
    ∃ events next, NativePath 0 m s events next (publicKeyReturned s) ∧ StateAgrees next (publicKeyReturned s) ∧
      SystemRegistersAgree m next ∧
      fieldAt (publicKeyReturned s) (s.reg 11#5) = reference seed ∧ (publicKeyReturned s).reg 10#5 = 0#64 := by
  obtain ⟨placement, read, _⟩ := publicKeyCaller_replay entry bytes
  obtain ⟨events, next, execution, agrees, sys⟩ := publicKey_sail s seed read.expand placement m board start
  exact ⟨events, next, execution, agrees, sys, publicKeyReturned_referenceFromOperands s seed read,
    publicKeyReturned_status s⟩

end Crypto.Ed25519.PublicKey.RISCV64
