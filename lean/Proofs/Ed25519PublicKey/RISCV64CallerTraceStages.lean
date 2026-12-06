import Proofs.Ed25519PublicKey.RISCV64CallerNativeResult
import Proofs.Ed25519PublicKey.RISCV64PublicKeyMatchedResult

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (reservedStack)

attribute [local irreducible] publicKeyExpanded publicKeyMultiplied publicKeyMultiplyEntry publicKeyExpandEntry
  expandSeedHashEntry mulEntryPointers mulComputed mulRound in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure PublicKeyCallerEarly (s : CPU) (seed : Vector UInt8 32) where
  wrapper : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed
  dispatch : CallerPointDispatch s seed
  expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s)
  placement : PointMulPlacement (publicKeyMultiplyEntry s)
  rounds : ∀ i < 256, PointMulIterationGeometry (mulRound s i)
  snapshot : SnapshotDisjoint (mulEntryPointers (publicKeyMultiplyEntry s)) 12#5 256
  output : PointOutputDisjoint (mulComputed (publicKeyMultiplyEntry s))
  abi : PointCoreABI (publicKeyMultiplyEntry s) (publicKeyMultiplied s)
  path : BorrowedPhase (publicKeyScope s).protected s (publicKeyMultiplied s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerPublicKeyEarly {s : CPU} {seed : Vector UInt8 32}
    (entry : PublicKeyCallerMemory s)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    Nonempty (PublicKeyCallerEarly s seed) := by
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
  exact ⟨⟨wrapped, dispatch, expanded, mulPath, rounds, snapshot, output, mulAbi, multiply⟩⟩

attribute [local irreducible] publicKeyEncodeEntry publicKeyEncoded encodePowerEntry encodeXEntry encodeYEntry in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
structure PublicKeyCallerLate (s : CPU) (seed : Vector UInt8 32) where
  placement : PublicKeyPlacement s
  operands : PublicKeyReadPlacement s seed
  dispatch : CallerEncoderDispatch s
  layout : EncoderBodyFlow (publicKeyEncodeEntry s)
  geometry : CallerEncodeBounds (publicKeyEncodeEntry s)
  powerEven : (encodePowerEntry (publicKeyEncodeEntry s)).pc.toNat % 2 = 0
  xEven : ((encodeXEntry (publicKeyEncodeEntry s)).reg 1#5).toNat % 2 = 0
  yEven : ((encodeYEntry (publicKeyEncodeEntry s)).reg 1#5).toNat % 2 = 0
  abi : PointCoreABI (publicKeyEncodeEntry s) (publicKeyEncoded s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerPublicKeyLate {s : CPU} {seed : Vector UInt8 32}
    (entry : PublicKeyCallerMemory s) (early : PublicKeyCallerEarly s seed) :
    Nonempty (PublicKeyCallerLate s seed) := by
  let caller := entry.init.expand.entry
  let dispatch := early.dispatch
  let expanded := early.expanded
  let mulAbi := early.abi
  let multiply := early.path
  let snapshot := early.snapshot
  let rounds := early.rounds
  let output := early.output
  let mulPath := early.placement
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
  exact ⟨⟨bundle, read, d, layout, geom, pEven, xEven, yEven, encodeAbi⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
