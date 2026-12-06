import Proofs.Ed25519PublicKey.X86CallerRootExpansion
import Proofs.Ed25519PublicKey.X86CallerRootEncoder

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

structure RootPublicKeyResources (windows : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  expansion : RootExpansionResources windows base auth s
  point : RootPointResources windows base auth s
  encoding : RootEncoderResources windows base auth s

structure RootPublicKeyBodyResult (windows : Bool) (base : Val) (auth : Authority) (s : Cpu)
    (seed : Vector UInt8 32) : Prop where
  expanded : CallerExpandResult windows base auth s seed
  pointDispatch : CallerPointDispatch windows base auth s
  points : CallerPublicPointResult windows base auth s seed
  pointMemory : PointMulCallerMemory windows base auth (publicMultiplyEntry windows s)
  encodeArgs : PublicAccess base auth (publicMultiplied windows s) publicKeyEncodeArgs
  encodeCall : Crypto.SHA512Block.X86_64.SeedCallPlacement publicKeyImage base auth (publicEncodeReady windows s) 61 publicEncodeDisplacement
  encoderDispatch : CallerEncodeDispatch windows base auth s
  encoder : CallerEncoderResult windows base auth (publicEncodeEntry windows s)
  path : LinkedPath windows base auth s (publicEncoded windows base s)
  answer : fieldAt (publicEncoded windows base s) (s.regs.get .rsi) = reference seed
  pc : (publicEncoded windows base s).rip = base + 66#64
  stack : (publicEncoded windows base s).regs.get .rsp = s.regs.get .rsp - 248#64
  live : (publicEncoded windows base s).ms = none

private theorem rootPointCode {windows base auth s}
    (memory : RootPointResources windows base auth s) :
    let p := base + 2624#64
    Crypto.X86_64.FieldReplay.loaded pointMulImage p s ∧
      Crypto.Poly1305.X86_64.CodeAuthority pointMulImage p auth := by
  have addr : imageBase windows base .pointMul = base + 2624#64 := by cases windows <;> rfl
  exact ⟨addr ▸ memory.images.pointText, addr ▸ memory.images.pointCode⟩

private structure RootPointRun (windows : Bool) (base : Val) (auth : Authority) (s : Cpu)
    (seed : Vector UInt8 32) : Prop where
  dispatch : CallerPointDispatch windows base auth s
  value : CallerPublicPointResult windows base auth s seed
  memory : PointMulCallerMemory windows base auth (publicMultiplyEntry windows s)
  path : LinkedPath windows base auth s (publicMultiplied windows s)
  pc : (publicMultiplied windows s).rip = base + 53#64
  sp : (publicMultiplied windows s).regs.get .rsp = s.regs.get .rsp - 248#64
  rbx : (publicMultiplied windows s).regs.get .rbx = s.regs.get .rsi
  live : (publicMultiplied windows s).ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
private theorem rootPoint_result {windows base auth s seed}
    (resources : RootPointResources windows base auth s) (entry : PublicKeyEntryMemory base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (expansion : CallerExpandResult windows base auth s seed) :
    RootPointRun windows base auth s seed := by
  have code := rootPointCode resources
  have dispatch := publicKeyPoint_dispatch entry expansion code.1 code.2
  have input := publicPoint_fromMemory (rootPointMemory_fromGeometry resources geometry) entry dispatch
  have result := callerPublicPoint_reference input (rootPointLiterals_fromGeometry resources geometry rights) dispatch expansion
  have path : LinkedPath windows base auth s (publicMultiplied windows s) := dispatch.path.trans result.full.native
  have pc : (publicMultiplied windows s).rip = base + 53#64 := result.full.linkedReturn.trans dispatch.returnPC
  have sp : (publicMultiplied windows s).regs.get .rsp = s.regs.get .rsp - 248#64 := by
    rw [show (publicMultiplied windows s).regs.get .rsp = _ from result.full.stack, dispatch.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨dispatch, result, input, path, pc, sp,
    (result.full.registers 0).trans dispatch.savedOutput, result.full.live⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem rootPublicKey_bodyResult {windows base auth s seed}
    (resources : RootPublicKeyResources windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (seedBytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    RootPublicKeyBodyResult windows base auth s seed := by
  let call := publicEncodeEntry windows s
  let entry := resources.expansion.routine.final.copy.update.init.expand.top
  have expanded := rootExpand_fromMemory resources.expansion geometry rights seedBytes
  have multiplied := rootPoint_result resources.point entry geometry rights expanded
  have addr := rootEncoderOffset windows base
  have encoder := resources.encoding.images
  obtain ⟨dispatch, args, callSite⟩ := publicKeyEncoder_dispatchWithPlacement entry multiplied.path multiplied.pc multiplied.sp multiplied.rbx multiplied.live
    (addr ▸ encoder.head) (addr ▸ encoder.code)
  have encoded := rootEncoder_fromGeometry resources.encoding entry geometry rights dispatch
  have point := publicKeyEncoder_pointMemory dispatch multiplied.pc multiplied.sp multiplied.live (addr ▸ encoder.code)
  have route : encodeReturned (imageBase windows base .pointEncode) call = publicEncoded windows base s := by
    rw [addr]
    rfl
  have path : LinkedPath windows base auth s (publicEncoded windows base s) :=
    dispatch.path.trans (route ▸ encoded.path)
  have answer : fieldAt (publicEncoded windows base s) (s.regs.get .rsi) = reference seed := by
    have independent := encoded.result
    rw [route, dispatch.out, point, multiplied.value.reference] at independent
    exact independent
  have pc : (publicEncoded windows base s).rip = base + 66#64 := (route ▸ encoded.tail.pc).trans dispatch.link
  have stack : (publicEncoded windows base s).regs.get .rsp = s.regs.get .rsp - 248#64 := by
    have exit : (publicEncoded windows base s).regs.get .rsp = call.regs.get .rsp + 8#64 := route ▸ encoded.tail.sp
    rw [exit, show call.regs.get .rsp = _ from dispatch.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact ⟨expanded, multiplied.dispatch, multiplied.value, multiplied.memory, args, callSite, dispatch, encoded, path, answer, pc, stack, route ▸ encoded.tail.live⟩

end Crypto.Ed25519.PublicKey.X86_64
