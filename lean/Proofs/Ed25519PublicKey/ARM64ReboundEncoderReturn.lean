import Proofs.Ed25519PublicKey.CallerGeometry
import Proofs.Ed25519PublicKey.ARM64ReboundEncoderFinish
import Proofs.Ed25519PublicKey.ARM64EncoderUpperFrame

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (runDecoded address_reconstruct caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry outputRegion)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (callerLeave leave_caller)
open Crypto.Reference.SHA512Block (Word)
def armProfile (windows : Bool) : LinkedProfile := if windows then .armWindows else .armUnix

private theorem nativeEncoderRestore (stored : Arm64.State) (access : EncoderRestoreAccess stored) :
    (runDecoded encodeRestore stored).pc = stored.mem.read64 (stored.sp + 96#64 + 8#64) ∧
      (runDecoded encodeRestore stored).sp = stored.sp + 192#64 := by
  unfold encodeRestore
  rw [leave_caller stored 96#12 access.aligned access.read]
  refine ⟨rfl, ?_⟩
  change stored.sp + 96#64 + 96#64 = _
  rw [BitVec.add_assoc]
  rfl

private theorem encoderSlotsPowerOffset (root : Word) (j : Fin 8) :
    root - 480#64 + BitVec.ofNat 64 (104 + j.val) = root - 384#64 + 8#64 + BitVec.ofNat 64 j.val := by
  rw [BitVec.ofNat_add, show BitVec.ofNat 64 104 = 96#64 + 8#64 from rfl,
    ← BitVec.add_assoc, ← BitVec.add_assoc,
    show 480#64 = 384#64 + 96#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem stackCellOutsideOutput {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (j : Fin 8) : 32 ≤ (s.sp - 384#64 + 8#64 + BitVec.ofNat 64 j.val - s.readReg64 .x1).toNat := by
  let p := s.sp - 384#64 + 8#64 + BitVec.ofNat 64 j.val
  have root : (stackAllocation (armProfile windows) s.sp).base = s.sp - 1504#64 := by cases windows <;> rfl
  have bound : 1128 + j.val < (stackAllocation (armProfile windows) s.sp).bytes := by
    cases windows <;> change 1128 + j.val < 1504 <;> have := j.isLt <;> omega
  have incl := caller_region_contains_offset _ geometry.stackValid _ bound
  have stack : (stackAllocation (armProfile windows) s.sp).Contains p := by
    unfold p
    rw [inStack s.sp 384 1120 (by decide), ← root, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    simpa only [← Nat.add_assoc] using incl
  change 32 ≤ (p - s.readReg64 .x1).toNat
  by_contra! near
  have result : (outputRegion (s.readReg64 .x1)).Contains p := by
    rw [← address_reconstruct (s.readReg64 .x1) p]
    exact caller_region_contains_offset _ geometry.outputValid _ near
  exact geometry.stackOutput p ⟨stack, result⟩

private theorem storedEncoderShape (base : Word) (entry : Arm64.State) :
    encodeStored base entry = encodedPointStored (encCanonY base entry) := rfl

attribute [local irreducible] encPowered encCanonY encodeStored encPowerEntry rootEncodeEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem encoderSavedLinkCell {windows : Bool} {base : Word} {s multiplied : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (start : RootPowerEntry base s multiplied) (pow : RootPowerFinish base s multiplied)
    (encode : RootEncoderFinish base s multiplied)
    (output : (rootEncodeEntry multiplied).readReg64 .x0 = s.readReg64 .x1) (j : Fin 8) :
    (encodeStored (base + 3792#64) (rootEncodeEntry multiplied)).mem.cells
      (s.sp - 384#64 + 8#64 + BitVec.ofNat 64 j.val) =
      (frameMem (rootEncodeEntry multiplied) 96#64).cells (s.sp - 384#64 + 8#64 + BitVec.ofNat 64 j.val) := by
  let enc := rootEncodeEntry multiplied
  let eb := base + 3792#64
  let pw := encPowerEntry enc
  let result := encPowered eb enc
  let final := encCanonY eb enc
  let p := s.sp - 384#64 + 8#64 + BitVec.ofNat 64 j.val
  let n := 104 + j.val
  have args := encPowerEntry_arguments enc start.encoderFrame
  have powKept := powerCopied_keepsAbove pow.placement start.seedFrame pow.reference start.seed args.1 n
    (by unfold n; omega) (by unfold n; have := j.isLt; omega)
  have localAddr : pw.sp + BitVec.ofNat 64 n = p := by
    rw [show pw.sp = _ from start.entryStack]
    exact encoderSlotsPowerOffset s.sp j
  change (powerCopied (eb + 976#64) pw).mem.cells (pw.sp + BitVec.ofNat 64 n) = pw.mem.cells (pw.sp + BitVec.ofNat 64 n) at powKept
  rw [localAddr] at powKept
  have powMem : result.mem = (powerCopied (eb + 976#64) pw).mem := pow.abi.memory
  have initial : result.mem.cells p = (frameMem enc 96#64).cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) powMem).trans
      (powKept.trans (congrArg (fun m : Arm64.Memory => m.cells p) args.2.2.2.2.2))
  have math := encoderArithmetic_keeps encode.place n (by unfold n; omega) (by unfold n; have := j.isLt; omega)
  have position : result.sp + BitVec.ofNat 64 n = p := (congrArg (· + BitVec.ofNat 64 n) pow.abi.stack).trans localAddr
  change final.mem.cells (result.sp + BitVec.ofNat 64 n) = result.mem.cells (result.sp + BitVec.ofNat 64 n) at math
  rw [position] at math
  have held : final.readReg64 .x19 = s.readReg64 .x1 := encode.tail.destination.trans output
  have outside := stackCellOutsideOutput geometry j
  have write := (encodeFinish_effect final encode.place.finish).memory
  have leaves : (encodeStored eb enc).mem.cells p = final.mem.cells p := by
    rw [storedEncoderShape, write]
    exact powerStoreWords_outside _ _ _ _ (held.symm ▸ outside)
  exact leaves.trans (math.trans initial)

private theorem encoderStoredRead (root : Word) (stored enc : Arm64.State)
    (entrySP : enc.sp = root - 288#64)
    (keep : ∀ j : Fin 8, stored.mem.cells (root - 384#64 + 8#64 + BitVec.ofNat 64 j.val) =
      (frameMem enc 96#64).cells (root - 384#64 + 8#64 + BitVec.ofNat 64 j.val)) :
    stored.mem.read64 (root - 384#64 + 8#64) = enc.readReg64 .lr := by
  have frameBase : enc.sp - 96#64 = root - 384#64 := by rw [entrySP, BitVec.sub_sub]; rfl
  have word : stored.mem.read64 (root - 384#64 + 8#64) = (frameMem enc 96#64).read64 (root - 384#64 + 8#64) :=
    read64_eq_of_cells _ keep
  have link : (frameMem enc 96#64).read64 (root - 384#64 + 8#64) = enc.readReg64 .lr := by
    rw [← frameBase]
    exact writeWords_word enc.mem (enc.sp - 96#64) (fun j => enc.readReg64 (savedRegister j)) 12 1 (by decide) (by decide)
  exact word.trans link

private theorem encodedRestoredAddress (stored : Arm64.State) (root link : Word)
    (stack : stored.sp = root - 480#64) (frame : EncoderRestoreAccess stored)
    (word : stored.mem.read64 (root - 384#64 + 8#64) = link) :
    (runDecoded encodeRestore stored).pc = link ∧ (runDecoded encodeRestore stored).sp = root - 288#64 := by
  have restored := nativeEncoderRestore stored frame
  have read : stored.sp + 96#64 = root - 384#64 := by
    rw [stack, show 480#64 = 384#64 + 96#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  constructor
  · rw [restored.1, read, word]
  · rw [restored.2, stack, show 480#64 = 288#64 + 192#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]


private theorem encoderReturnShape (base : Word) (s : Arm64.State) :
    encodeReturned base s = runDecoded encodeRestore (encodeStored base s) := rfl

private theorem encodeReturnOfFrame (base root pc : Word) (enc : Arm64.State)
    (stack : (encodeStored base enc).sp = root - 480#64)
    (frame : EncoderRestoreAccess (encodeStored base enc))
    (word : (encodeStored base enc).mem.read64 (root - 384#64 + 8#64) = enc.readReg64 .lr)
    (link : enc.readReg64 .lr = pc) :
    (encodeReturned base enc).pc = pc ∧ (encodeReturned base enc).sp = root - 288#64 := by
  have restored := encodedRestoredAddress (encodeStored base enc) root (enc.readReg64 .lr) stack frame word
  have shape := encoderReturnShape base enc
  exact ⟨(congrArg Arm64.State.pc shape).trans (restored.1.trans link),
    (congrArg Arm64.State.sp shape).trans restored.2⟩

attribute [local irreducible] encodeReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem reboundStoredStack {base : Word} {s multiplied : Arm64.State}
    (encoder : RootEncoderFinish base s multiplied) :
    (encodeStored (base + 3792#64) (rootEncodeEntry multiplied)).sp = s.sp - 480#64 :=
  (congrArg Arm64.State.sp (storedEncoderShape _ _)).trans
    ((encodeFinish_effect _ encoder.place.finish).stack.trans encoder.tail.stack)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem reboundStoredLink {windows : Bool} {base : Word} {s multiplied : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (entry : RootEncodeStart base s multiplied) (power : RootPowerEntry base s multiplied)
    (finish : RootPowerFinish base s multiplied) (encoder : RootEncoderFinish base s multiplied)
    (output : (rootEncodeEntry multiplied).readReg64 .x0 = s.readReg64 .x1) :
    (encodeStored (base + 3792#64) (rootEncodeEntry multiplied)).mem.read64
      (s.sp - 384#64 + 8#64) = (rootEncodeEntry multiplied).readReg64 .lr :=
  encoderStoredRead s.sp _ _ entry.stack (encoderSavedLinkCell geometry power finish encoder output)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem reboundEncoderReturn {windows : Bool} {base : Word} {s multiplied : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (entry : RootEncodeStart base s multiplied) (power : RootPowerEntry base s multiplied)
    (finish : RootPowerFinish base s multiplied) (encoder : RootEncoderFinish base s multiplied)
    (output : (rootEncodeEntry multiplied).readReg64 .x0 = s.readReg64 .x1) :
    let out := encodeReturned (base + 3792#64) (rootEncodeEntry multiplied)
    out.pc = base + 76#64 ∧ out.sp = s.sp - 288#64 := by
  exact encodeReturnOfFrame (base + 3792#64) s.sp (base + 76#64) (rootEncodeEntry multiplied)
    (reboundStoredStack encoder) encoder.restore (reboundStoredLink geometry entry power finish encoder output) entry.link

end Crypto.Ed25519.PublicKey.ARM64.Rebound
