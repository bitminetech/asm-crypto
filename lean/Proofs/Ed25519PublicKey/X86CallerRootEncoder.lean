import Proofs.Ed25519PublicKey.X86CallerEncodeEpilogue
import Proofs.Ed25519PublicKey.X86CallerEncodeBodyValues
import Proofs.Ed25519PublicKey.X86CallerEncodeSource

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)

structure RootEncoderResources (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  images : EncoderNativeImages windows base auth s
  expRead : FieldReadBytes auth (base + 7056#64) 32
  expWords : ∀ j : Fin 4, s.mem.readSize .q (base + 7056#64 + BitVec.ofNat 64 (8 * j.val)) =
    Crypto.X25519.Invert.exponentWord j.val
  stackRead : FieldReadBytes auth (rootPointStackFloor s) 1416
  stackWrite : FieldWriteBytes auth (rootPointStackFloor s) 1416
  output : FieldWriteBytes auth (s.regs.get .rsi) 32

theorem rootEncoderOffset (windows : Bool) (base : Val) :
    imageBase windows base .pointEncode = base + 4672#64 := by cases windows <;> rfl

set_option maxRecDepth 8192 in
private theorem rootEncoderExponent (windows : Bool) (base : Val) :
    literalRegion (x86Profile windows) base .exponent =
      ⟨imageBase windows base .pointEncode + 2384#64, 32⟩ := by
  cases windows <;> simp only [x86Profile, literalRegion, literalExtent, regionAt, imageBase, routineExtent, BitVec.add_assoc] <;> rfl

private theorem encoderPosition {windows base auth s called} (dispatch : CallerEncodeDispatchState windows base auth s called) :
    let e := called
    callerStack e 104#64 - 208#64 = rootPointStackFloor s + 800#64 ∧
    callerStack e 104#64 = rootPointStackFloor s + 1008#64 := by
  dsimp only
  rw [callerStack, dispatch.stack]
  constructor <;> (simp only [rootPointStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl)

theorem rootEncoder_startMemory {windows base auth s called}
    (memory : RootEncoderResources windows base auth s)
    (dispatch : CallerEncodeDispatchState windows base auth s called)
    (active : called.ms = none) :
    CallerEncoderStartMemory windows base auth called := by
  have floor := (encoderPosition dispatch).1
  have point : called.regs.get .rsi =
      called.regs.get .rsp + 72#64 := by
    rw [dispatch.source, dispatch.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨memory.images.follow dispatch.path, dispatch.pc.trans (rootEncoderOffset windows base).symm,
    active, point, ?_, ?_⟩
  · intro j fit
    rw [floor, BitVec.add_assoc, ← show BitVec.ofNat 64 800 = 800#64 from rfl, ← BitVec.ofNat_add]
    exact memory.stackRead (800 + j) (by omega)
  · intro j fit
    rw [floor, BitVec.add_assoc, ← show BitVec.ofNat 64 800 = 800#64 from rfl, ← BitVec.ofNat_add]
    exact memory.stackWrite (800 + j) (by omega)

theorem rootEncoder_table {windows base auth s called}
    (memory : RootEncoderResources windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (dispatch : CallerEncodeDispatchState windows base auth s called) :
    EncoderExponentMemory auth (imageBase windows base .pointEncode + 2384#64) called := by
  have addr : imageBase windows base .pointEncode + 2384#64 = base + 7056#64 := by
    rw [rootEncoderOffset, BitVec.add_assoc]
    rfl
  have table : EncoderExponentMemory auth (imageBase windows base .pointEncode + 2384#64) s := by
    refine ⟨addr.symm ▸ memory.expRead, ?_, addr.symm ▸ memory.expWords⟩
    intro j fit
    have hit : j < (literalRegion (x86Profile windows) base .exponent).bytes := by
      rw [rootEncoderExponent]
      exact fit
    have readonly := x86LiteralReadonly geometry rights .exponent j hit
    rwa [rootEncoderExponent] at readonly
  exact table.follow dispatch.path

theorem rootEncoder_outputSeparate {windows base auth s called}
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (dispatch : CallerEncodeDispatchState windows base auth s called) :
    EncoderOutputSeparation called := by
  intro j fit
  let e := called
  let p := callerStack e 104#64 + BitVec.ofNat 64 (64 + j)
  let delta := (p - s.regs.get .rsi).toNat
  have bound : p = (stackAllocation (x86Profile windows) (s.regs.get .rsp)).base +
      BitVec.ofNat 64 (1008 + (64 + j)) := by
    change callerStack e 104#64 + BitVec.ofNat 64 (64 + j) = _
    rw [(encoderPosition dispatch).2, x86StackFloor, BitVec.add_assoc, ← show BitVec.ofNat 64 1008 = 1008#64 from rfl,
      ← BitVec.ofNat_add]
  have stack : (stackAllocation (x86Profile windows) (s.regs.get .rsp)).Contains p := by
    rw [bound]
    exact caller_region_contains_offset _ geometry.stackValid _ (by rw [x86StackLength]; omega)
  rw [dispatch.out]
  change 32 ≤ delta
  by_contra! near
  have atOutput := address_reconstruct (s.regs.get .rsi) p
  have output : (outputRegion (s.regs.get .rsi)).Contains p := by
    rw [← atOutput]
    exact caller_region_contains_offset _ geometry.outputValid delta near
  exact geometry.stackOutput p ⟨stack, output⟩

structure CallerEncoderResult (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) : Prop where
  body : CallerEncoderBody windows root auth s
  tail : CallerEncoderTail windows root auth s
  placement : EncodePlacement (imageBase windows root .pointEncode) auth s
  referencePlacement : EncodeReferencePlacement (imageBase windows root .pointEncode) s
  result : fieldAt (encodeReturned (imageBase windows root .pointEncode) s) (s.regs.get .rdi) =
    encode (encodingPoint s).point
  path : LinkedPath windows root auth s (encodeReturned (imageBase windows root .pointEncode) s)

set_option maxRecDepth 8192 in
private theorem encoderNativeResult {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s) (body : CallerEncoderBody windows root auth s)
    (tail : CallerEncoderTail windows root auth s) :
    CallerEncoderResult windows root auth s := by
  let code := imageBase windows root .pointEncode
  have math := callerEncoderBody_values memory body
  have placement : EncodePlacement code auth s :=
    ⟨body.start.save, body.power.native.place, body.affineX.native.place, body.affineY.native.place,
      body.freezeX.native.place, body.freezeY.native.place, tail.write, tail.ret⟩
  have input : EncodeReferencePlacement code s :=
    ⟨body.power.math, math.z, math.x, math.y, math.inverseX, math.inverseY, math.rawX, math.rawY,
      math.savedX, math.savedY, body.freezeX.transfer, body.freezeY.transfer, tail.copy,
      body.output, tail.storedLive, tail.returnTarget⟩
  exact ⟨body, tail, placement, input, encodeReturned_reference placement input, body.path.trans tail.path⟩

set_option maxRecDepth 8192 in
theorem callerEncoder_fromMemory {windows root auth s}
    (start : CallerEncoderStartMemory windows root auth s)
    (table : EncoderExponentMemory auth (imageBase windows root .pointEncode + 2384#64) s)
    (dest : FieldWriteBytes auth (s.regs.get .rdi) 32) (apart : EncoderOutputSeparation s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    CallerEncoderResult windows root auth s := by
  have body := callerEncoderBody_fromMemory start table
  have tail := callerEncoder_tail start body dest apart link
  exact encoderNativeResult start body tail

private theorem rootEncoder_returnLegal {windows base auth s called}
    (initial : PublicKeyEntryMemory base auth s) (dispatch : CallerEncodeDispatchState windows base auth s called) :
    canonical (called.mem.readSize .q
      (called.regs.get .rsp)) = true := by
  rw [dispatch.link]
  exact (initial.code.code 66 (by decide +kernel)).1

set_option maxRecDepth 8192 in
theorem rootEncoder_fromGeometry {windows base auth s called}
    (memory : RootEncoderResources windows base auth s)
    (initial : PublicKeyEntryMemory base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (dispatch : CallerEncodeDispatchState windows base auth s called) :
    CallerEncoderResult windows base auth called := by
  have start := rootEncoder_startMemory memory dispatch dispatch.active
  have table := rootEncoder_table memory geometry rights dispatch
  have dest : FieldWriteBytes auth (called.regs.get .rdi) 32 := dispatch.out.symm ▸ memory.output
  exact callerEncoder_fromMemory start table dest (rootEncoder_outputSeparate geometry dispatch)
    (rootEncoder_returnLegal initial dispatch)

end Crypto.Ed25519.PublicKey.X86_64
