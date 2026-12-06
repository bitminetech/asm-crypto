import Proofs.Ed25519PublicKey.ARM64CallerSHAWrapperPlacement

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

structure CallerSHAImages (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  expand : (expandProgram windows (base + 832#64)).CodeLoaded s.mem
  wrapper : (seedWrapperProgram (base + 832#64 + expandHashOffset windows)).CodeLoaded s.mem
  init : (seedInitProgram (base + 832#64 + expandHashOffset windows + 112#64)).CodeLoaded s.mem
  update : (SeedRoutine.update.image (base + 832#64 + expandHashOffset windows + 160#64)).CodeLoaded s.mem
  finalizer : (seedFinalProgram (base + 832#64 + expandHashOffset windows + 384#64)).CodeLoaded s.mem
  blocks : (blockProgram (base + 832#64 + expandHashOffset windows + 384#64 + 240#64)).CodeLoaded s.mem

set_option maxRecDepth 8192 in
theorem publicKey_shaWrapperFromCaller {windows : Bool} {base : Word} {s : Arm64.State}
    {seed : Vector UInt8 32}
    (caller : PublicKeyEntryCall windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (images : CallerSHAImages windows base s)
    (seedRead : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (seedBytes : CallerSeedLoaded s seed)
    (ivRead : ∀ i < 8, s.mem.canRead (initHashAddress windows base + BitVec.ofNat 64 (8 * i)) 8 = true)
    (constants : CallerRoundTable windows base s) :
    WrapperPlacement (base + 832#64 + expandHashOffset windows) (callerSHAState windows s) := by
  have start := publicKey_shaInitStage caller geometry scope images.expand images.wrapper images.init seedRead seedBytes ivRead
  have update := publicKey_shaUpdateStage caller start images.wrapper images.update
  have final := publicKey_shaFinalEntry caller update images.wrapper images.finalizer
  have length := publicKey_shaFinalCount caller update
  have pad := publicKey_shaPadded caller final length
  have compress := publicKey_shaBlockStage caller pad geometry scope constants images.blocks
  have emit := publicKey_shaDigestStage caller final pad compress
  have done := publicKey_shaFinalPlacement caller final emit
  exact publicKey_shaWrapperPlacement caller start update final done images.wrapper

end Crypto.Ed25519.PublicKey.ARM64
