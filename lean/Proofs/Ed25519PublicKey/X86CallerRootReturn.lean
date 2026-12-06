import Proofs.Ed25519PublicKey.X86CallerRootResult
import Proofs.Ed25519PublicKey.X86CallerPointOuterFrame
import Proofs.Ed25519PublicKey.X86CallerEncodeOuterFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase savedOffset)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.SHA512Block.X86_64 (MachineSeedPath)
open Crypto.ARM64.Imported (address_delta address_reconstruct caller_region_contains_offset)

structure RootReturnResources (auth : Authority) (s : Cpu) : Prop where
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  read : FieldReadBytes auth (s.regs.get .rsp) 8

private theorem rootSaveOffset (s : Cpu) (j : Nat) :
    savedBase s + BitVec.ofNat 64 j = rootPointStackFloor s + BitVec.ofNat 64 (1368 + j) := by
  have p : savedBase s = rootPointStackFloor s + 1368#64 := by
    simp only [savedBase, rootPointStackFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [p, BitVec.add_assoc, ← show BitVec.ofNat 64 1368 = 1368#64 from rfl, ← BitVec.ofNat_add]

private theorem encodedFloor {windows base auth s called} (dispatch : CallerEncodeDispatchState windows base auth s called) :
    encoderCallerFloor called = s.regs.get .rsp - 616#64 := by
  rw [encoderCallerFloor, callerStack, dispatch.stack, BitVec.sub_sub, BitVec.sub_sub, BitVec.sub_sub]
  rfl

private theorem savedOutputGap {windows base auth s called}
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (dispatch : CallerEncodeDispatchState windows base auth s called) (i : Fin 48) :
    32 ≤ (savedBase s + BitVec.ofNat 64 i.val - called.regs.get .rdi).toNat := by
  let p := savedBase s + BitVec.ofNat 64 i.val
  rw [dispatch.out]
  change 32 ≤ (p - s.regs.get .rsi).toNat
  by_contra! near
  have atStack : p = (stackAllocation (x86Profile windows) (s.regs.get .rsp)).base +
      BitVec.ofNat 64 (1368 + i.val) := by
    rw [x86StackFloor]
    exact rootSaveOffset s i.val
  have onStack : (stackAllocation (x86Profile windows) (s.regs.get .rsp)).Contains p := by
    rw [atStack]
    exact caller_region_contains_offset _ geometry.stackValid _
      (by rw [x86StackLength]; have := i.isLt; omega)
  have inOutput := caller_region_contains_offset _ geometry.outputValid _ near
  have eq := address_reconstruct (s.regs.get .rsi) p
  exact geometry.stackOutput p ⟨onStack, eq ▸ inOutput⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem rootPoint_keepsSave {windows base auth s seed}
    (body : RootPublicKeyBodyResult windows base auth s seed) (i : Fin 48) :
    (publicMultiplied windows s).mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (publicSaved s).mem.read (savedBase s + BitVec.ofNat 64 i.val) := by
  let p := savedBase s + BitVec.ofNat 64 i.val
  have pointFloor : pointCallerFloor (publicMultiplyEntry windows s) = rootPointStackFloor s := by
    rw [pointCallerFloor, body.pointDispatch.stack, BitVec.sub_sub]
    rfl
  have pointGap : 1360 ≤ (p - pointCallerFloor (publicMultiplyEntry windows s)).toNat := by
    rw [pointFloor, show p = _ from rootSaveOffset s i.val, address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have point : (publicMultiplied windows s).mem.read p = (publicMultiplyEntry windows s).mem.read p :=
    callerPointMul_keepsOuter body.pointMemory p pointGap
  exact point.trans ((body.pointDispatch.rootFrame i).trans (body.expanded.rootFrame i))

set_option maxRecDepth 32768 in
private theorem rootEncoderCall_keepsSave {windows base auth s seed}
    (memory : RootEncoderResources windows base auth s)
    (body : RootPublicKeyBodyResult windows base auth s seed) (i : Fin 48) :
    (publicEncodeEntry windows s).mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (publicMultiplied windows s).mem.read (savedBase s + BitVec.ofNat 64 i.val) := by
  let p := savedBase s + BitVec.ofNat 64 i.val
  let call := publicEncodeEntry windows s
  have pc : (publicMultiplied windows s).rip = base + 53#64 :=
    body.points.full.linkedReturn.trans body.pointDispatch.returnPC
  have sp : (publicMultiplied windows s).regs.get .rsp = s.regs.get .rsp - 248#64 := by
    rw [show (publicMultiplied windows s).regs.get .rsp = _ from body.points.full.stack,
      body.pointDispatch.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have above : 8 ≤ (p - ((publicMultiplied windows s).regs.get .rsp - 8#64)).toNat := by
    have a : savedBase s = s.regs.get .rsp - 256#64 + 208#64 := by
      simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [sp, BitVec.sub_sub, show 248#64 + 8#64 = 256#64 from rfl]
    change 8 ≤ (savedBase s + BitVec.ofNat 64 i.val - (s.regs.get .rsp - 256#64)).toNat
    rw [a, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 208 = 208#64 from rfl, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have addr := rootEncoderOffset windows base
  exact publicKeyEncoder_callOutside pc body.points.full.live (addr ▸ memory.images.code) p above
set_option maxRecDepth 32768 in
private theorem rootEncoderBody_keepsSave {windows base auth s call}
    (memory : RootEncoderResources windows base auth s)
    (initial : PublicKeyEntryMemory base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (dispatch : CallerEncodeDispatchState windows base auth s call) (i : Fin 48) :
    (encodeReturned (imageBase windows base .pointEncode) call).mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      call.mem.read (savedBase s + BitVec.ofNat 64 i.val) := by
  let p := savedBase s + BitVec.ofNat 64 i.val
  have lower : 360 ≤ (p - encoderCallerFloor call).toNat := by
    have atOffset : savedBase s = s.regs.get .rsp - 616#64 + 568#64 := by
      simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    change 360 ≤ (savedBase s + BitVec.ofNat 64 i.val - encoderCallerFloor call).toNat
    rw [atOffset, encodedFloor dispatch, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 568 = 568#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have start := rootEncoder_startMemory memory dispatch dispatch.active
  have table := rootEncoder_table memory geometry rights dispatch
  have dest : FieldWriteBytes auth (call.regs.get .rdi) 32 := dispatch.out.symm ▸ memory.output
  have link : canonical (call.mem.readSize .q (call.regs.get .rsp)) = true := by
    rw [show call.mem.readSize .q (call.regs.get .rsp) = _ from dispatch.link]
    exact (initial.code.code 66 (by decide +kernel)).1
  exact callerEncoder_keepsOuter start table dest (rootEncoder_outputSeparate geometry dispatch) link p lower
    (savedOutputGap geometry dispatch i)
set_option maxRecDepth 32768 in
theorem rootPublicKey_keepsSave {windows base auth s seed}
    (memory : RootPublicKeyResources windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (body : RootPublicKeyBodyResult windows base auth s seed) (i : Fin 48) :
    (publicEncoded windows base s).mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (publicSaved s).mem.read (savedBase s + BitVec.ofNat 64 i.val) := by
  have first := rootPoint_keepsSave body i
  have call := rootEncoderCall_keepsSave memory.encoding body i
  have final := rootEncoderBody_keepsSave memory.encoding memory.expansion.routine.final.copy.update.init.expand.top
    geometry rights body.encoderDispatch i
  rw [rootEncoderOffset] at final
  exact final.trans (call.trans first)

private theorem encoded_keepsReturn {windows base auth s seed} (body : RootPublicKeyBodyResult windows base auth s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth) :
    (publicEncoded windows base s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  obtain ⟨_, trace⟩ := body.path
  apply Mem.readN_congr
  intro j fit
  let p := s.regs.get .rsp + BitVec.ofNat 64 j
  have atLink : (incomingReturn (x86Profile windows) (s.regs.get .rsp)).Contains p := by
    have limit : j < (incomingReturn (x86Profile windows) (s.regs.get .rsp)).bytes := by cases windows <;> exact fit
    cases windows <;> exact caller_region_contains_offset _ geometry.returnValid j limit
  have held : (publicKeyScope windows base s).shared p := .inr (.inr (.inr atLink))
  exact trace.keepsReadOnly p (fun w => geometry.separates p held (rights.write p w))

private theorem rootRestoreRead {windows root auth s} {encoded : Cpu} (memory : RootPublicKeyResources windows root auth s)
    (body : encoded.regs.get .rsp = s.regs.get .rsp - 248#64) (incoming : RootReturnResources auth s) :
    FieldReadBytes auth (encoded.regs.get .rsp + 200#64) 56 := by
  intro j fit
  have addr : encoded.regs.get .rsp + 200#64 = savedBase s := by
    rw [body, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [addr]
  by_cases saved : j < 48
  · rw [rootSaveOffset]
    exact memory.point.read (1368 + j) (by omega)
  · have same : savedBase s + BitVec.ofNat 64 j = s.regs.get .rsp + BitVec.ofNat 64 (j - 48) := by
      have n : j = 48 + (j - 48) := by omega
      conv_lhs => rw [n]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, savedBase, BitVec.sub_add_cancel]
    rw [same]
    exact incoming.read (j - 48) (by omega)

private theorem rootReturnMarker (s : Cpu) (live : s.ms = none) :
    let ready := markPublicKeyResult s
    ready.mem = s.mem ∧ ready.regs.get .rsp = s.regs.get .rsp ∧ ready.ms = none := by
  unfold markPublicKeyResult
  rw [step_mov_reg_imm _ _ _ live]
  exact ⟨rfl, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), live⟩

structure RootPublicKeyResult (windows : Bool) (base : Val) (auth : Authority) (s : Cpu)
    (seed : Vector UInt8 32) : Prop where
  path : LinkedPath windows base auth s (publicKeyReturned windows base s)
  restore : PublicAccess base auth (publicEncoded windows base s) publicKeyRestore
  body : RootPublicKeyBodyResult windows base auth s seed
  answer : fieldAt (publicKeyReturned windows base s) (s.regs.get .rsi) = reference seed
  abi : PublicKeyABI s (publicKeyReturned windows base s)

private theorem rootSavedFrame_assemble {s encoded : Cpu} (initialLive : s.ms = none)
    (active : encoded.ms = none) (stack : encoded.regs.get .rsp = s.regs.get .rsp - 248#64)
    (frame : ∀ i : Fin 48, encoded.mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (publicSaved s).mem.read (savedBase s + BitVec.ofNat 64 i.val))
    (link : encoded.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    PublicKeySavedFrame s (markPublicKeyResult encoded) := by
  let ready := markPublicKeyResult encoded
  have cursor := rootReturnMarker encoded active
  have mem : ready.mem = encoded.mem := cursor.1
  have sp : ready.regs.get .rsp = (publicSaved s).regs.get .rsp := by
    rw [show ready.regs.get .rsp = _ from cursor.2.1, stack,
      (publicKeySaved_effect s initialLive).2.2.1, Regs.get_set_same]
  have retained (i : Fin 6) : ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (publicSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [mem]
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame ⟨savedOffset i + j, by unfold savedOffset; have := i.isLt; omega⟩
  have readyLink : ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) :=
    (congrArg (fun m : Mem => m.readSize .q (s.regs.get .rsp)) mem).trans link
  have saved : PublicKeySavedFrame s ready := publicKeySavedFrame_of_preservation s ready initialLive cursor.2.2
    sp readyLink canonicalLink retained
  exact saved

private theorem rootReady_shape (windows : Bool) (base : Val) (s : Cpu) :
    publicKeyReadyReturn windows base s = markPublicKeyResult (publicEncoded windows base s) := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem rootSavedFrame {windows base auth s seed}
    (memory : RootPublicKeyResources windows base auth s) (incoming : RootReturnResources auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (body : RootPublicKeyBodyResult windows base auth s seed) :
    PublicKeySavedFrame s (publicKeyReadyReturn windows base s) := by
  rw [rootReady_shape]
  exact rootSavedFrame_assemble memory.expansion.routine.final.copy.update.init.expand.top.live
    body.live body.stack (rootPublicKey_keepsSave memory geometry rights body)
    (encoded_keepsReturn body geometry rights) incoming.link

private theorem rootFinal_shape (windows : Bool) (base : Val) (s : Cpu) :
    publicKeyReturned windows base s = run publicKeyRestore (publicEncoded windows base s) := rfl

private theorem rootReturn_assemble {windows base auth s encoded}
    (memory : RootPublicKeyResources windows base auth s) (incoming : RootReturnResources auth s)
    (path : LinkedPath windows base auth s encoded)
    (pc : encoded.rip = base + 66#64) (live : encoded.ms = none)
    (stack : encoded.regs.get .rsp = s.regs.get .rsp - 248#64)
    (link : encoded.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) :
    LinkedPath windows base auth encoded (run publicKeyRestore encoded) ∧
      PublicAccess base auth encoded publicKeyRestore := by
  have entry := memory.expansion.routine.final.copy.update.init.expand.top
  have rootCode : imageBase windows base .publicKey = base := by cases windows <;> exact BitVec.add_zero _
  obtain ⟨_, trace⟩ := path
  have text := trace.keepsText entry.text entry.code
  have valid : canonical (encoded.mem.readSize .q (encoded.regs.get .rsp + 200#64 + 48#64)) = true := by
    rw [stack, BitVec.add_assoc, show 200#64 + 48#64 = 248#64 from rfl, BitVec.sub_add_cancel, link]
    exact incoming.link
  have epilogue := publicKeyRestore_fromMemory ⟨text, entry.code, pc, live, valid,
    rootRestoreRead memory stack incoming⟩
  exact ⟨LinkedPath.fromScalar (routine := .publicKey) (fun _ => by rw [routineFetch, rootCode])
    (MachineSeedPath.fragment epilogue), epilogue⟩

set_option maxRecDepth 32768 in
private theorem rootReturn_path {windows base auth s seed}
    (memory : RootPublicKeyResources windows base auth s) (incoming : RootReturnResources auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (body : RootPublicKeyBodyResult windows base auth s seed) :
    LinkedPath windows base auth (publicEncoded windows base s) (publicKeyReturned windows base s) ∧
      PublicAccess base auth (publicEncoded windows base s) publicKeyRestore := by
  rw [rootFinal_shape]
  exact rootReturn_assemble memory incoming body.path body.pc body.live body.stack (encoded_keepsReturn body geometry rights)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 14000000 in
theorem rootPublicKey_fromMemory {windows base auth s seed}
    (memory : RootPublicKeyResources windows base auth s) (incoming : RootReturnResources auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (seedBytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    RootPublicKeyResult windows base auth s seed := by
  have body := rootPublicKey_bodyResult memory geometry rights seedBytes
  have saved := rootSavedFrame memory incoming geometry rights body
  obtain ⟨abi, restoredMem⟩ := publicKeyReturned_abi windows base s body.live saved
  obtain ⟨path, restore⟩ := rootReturn_path memory incoming geometry rights body
  have answer : fieldAt (publicKeyReturned windows base s) (s.regs.get .rsi) = reference seed := by
    unfold fieldAt Crypto.X25519.Add.X86_64.memoryWords
    rw [restoredMem]
    exact body.answer
  exact ⟨body.path.trans path, restore, body, answer, abi⟩

end Crypto.Ed25519.PublicKey.X86_64
