import Proofs.Ed25519PublicKey.ARM64CallerEncoderReturn
import Proofs.Ed25519PublicKey.ARM64CallerMulFinish
import Proofs.Ed25519PublicKey.ARM64CallerExpandPlacement
import Proofs.Ed25519PublicKey.ARM64PublicKeyScheduleResultTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline
open Crypto.Ed25519.PublicKey (CallerGeometry literalRegion reference)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Poly1305.ARM64 (leave_caller callerLeave)
open Crypto.Reference.SHA512Block (Word)

structure PublicKeyLinkedCaller (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  entry : PublicKeyEntryCall windows base s
  sha : CallerSHAImages windows base s
  mul : CallerMulText windows base s
  encoder : (encodeProgram (base + 3760#64)).CodeLoaded s.mem
  power : PowerLoopText (base + 3760#64 + 976#64) s
  fieldMul : (fieldProgram .mul (base + 3760#64 + 1296#64)).CodeLoaded s.mem
  freeze : (freezeProgram (base + 3760#64 + 1168#64)).CodeLoaded s.mem
  iv : ∀ i < 8, s.mem.canRead (initHashAddress windows base + BitVec.ofNat 64 (8 * i)) 8 = true
  constants : CallerRoundTable windows base s
  exponent : PowerLoopTable (base + 5832#64) s
  coefficient : ∀ j : Fin 4, s.mem.canRead (base + 5896#64 + BitVec.ofNat 64 (j.val * 8)) 8 = true
  output : ∀ j : Fin 4, s.mem.canWrite (s.readReg64 .x1 + BitVec.ofNat 64 (j.val * 8)) 8 = true

private theorem exponentOutside {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (j : Fin 32) : ¬(publicKeyScope windows base s).exclusive (base + 5832#64 + BitVec.ofNat 64 j.val) := by
  let p := base + 5832#64 + BitVec.ofNat 64 j.val
  have literal : (literalRegion (armProfile windows) base .exponent).Contains p := by
    have shape : literalRegion (armProfile windows) base .exponent = ⟨base + 5832#64, 32⟩ := by
      cases windows <;> rfl
    have valid : (Region.mk (base + 5832#64) 32).Valid := shape ▸ geometry.literalExtent .exponent
    rw [shape]
    exact caller_region_contains_offset (Region.mk (base + 5832#64) 32) valid j.val j.isLt
  exact geometry.separates p (Or.inr (Or.inl ⟨.exponent, literal⟩))

private theorem statusCursor (s : Arm64.State) :
    (runDecoded publicKeyStatusCode s).pc = s.pc + 4#64 ∧
    (runDecoded publicKeyStatusCode s).sp = s.sp ∧
    (runDecoded publicKeyStatusCode s).status = s.status := ⟨rfl, rfl, rfl⟩

private theorem restoredWholeStatus (s : Arm64.State)
    (aligned : ((s.sp + 192#64) &&& 15#64 == 0#64) = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded publicKeyRestore s).status = s.status := by
  unfold publicKeyRestore
  rw [leave_caller s 192#12 aligned readable]
  rfl

structure CallerPublicKeyTail (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  text : (publicKeyProgram base).CodeLoaded (publicKeyEncoded windows base s).mem
  pc : (publicKeyReadyReturn windows base s).pc = base + 80#64
  live : (publicKeyReadyReturn windows base s).status = .Running
  returned : (publicKeyReturned windows base s).status = .Running

set_option maxRecDepth 8192 in
theorem publicKey_tailFromEncoder {windows : Bool} {base : Word} {s : Arm64.State}
    (entry : PublicKeyEntryCall windows base s) (encode : CallerEncoderAdmission windows base s)
    (done : EncoderCallerReturn windows base s) : CallerPublicKeyTail windows base s := by
  let encoded := publicKeyEncoded windows base s
  let ready := publicKeyReadyReturn windows base s
  obtain ⟨_, ran⟩ := encode.path
  have text := ran.keepsCode entry.code
  have cursor := statusCursor encoded
  have retPC : ready.pc = base + 80#64 := by
    rw [show ready.pc = _ from cursor.1, done.pc, BitVec.add_assoc]
    rfl
  have live : ready.status = .Running := cursor.2.2.trans encode.place.returned
  have marked := PublicKeyPath.fragment publicKey_decodes.2.2.2.2.2.2.2.1 done.pc text live
  obtain ⟨_, readyReplay⟩ := marked.linked
  have frame : ready.sp + 192#64 = s.sp - 96#64 := by
    rw [show ready.sp = _ from cursor.2.1, done.stack, show 288#64 = 96#64 + 192#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have align : ((ready.sp + 192#64) &&& 15#64 == 0#64) = true := by
    rw [frame]
    exact beq_iff_eq.mpr (subAligned s.sp 96 (by have := entry.available; omega) (by decide) (beq_iff_eq.mp entry.aligned))
  have words (i : Fin 12) : ready.mem.canRead (ready.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [frame]
    exact readyReplay.keepsReadable _ _ (ran.keepsReadable _ _
      (publicKey_savedSlot_grants windows s entry.available entry.read entry.stable entry.write i).1)
  have returned : (publicKeyReturned windows base s).status = .Running :=
    (restoredWholeStatus ready align words).trans live
  exact ⟨text, retPC, live, returned⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_placementFromCaller {windows : Bool} {base : Word} {s : Arm64.State} {seed : Vector UInt8 32}
    (call : PublicKeyLinkedCaller windows base s) (data : PublicKeyStaticInputs windows base s seed)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem) :
    PublicKeyPlacement windows base s := by
  have initial := call.entry
  have bottom := subAligned s.sp 96 (by have := initial.available; omega) (by decide) (beq_iff_eq.mp initial.aligned)
  have early := publicKey_entryCursor windows base s initial.entry initial.running initial.aligned bottom
    initial.available initial.read initial.stable initial.write
  have enter := publicKey_linkedEntryEventsFromCaller initial.entry initial.running initial.code initial.aligned bottom
    initial.available initial.read initial.stable initial.write
  have expanded := publicKey_expandPlacementFromCaller initial data.geometry scope call.sha data.readSeed data.seedBytes call.iv call.constants
  have pointEntry := publicKey_pointEntryFromExpansion initial call.sha.expand expanded
  have scalarStart := publicKey_mulStartFromEntry initial pointEntry call.mul data.readBase call.coefficient
  have multiplied := publicKey_mulFinishFromStart scalarStart
  have encEntry := publicKey_encodeEntryFromMulABI initial pointEntry multiplied.abi multiplied.path
  have powerEntry := publicKey_powerEntryFromEncoder initial encEntry call.encoder
  have separate := exponentOutside data.geometry
  have powerStart := publicKey_powerStartFromEntry initial powerEntry call.power call.exponent scope separate
  have power := publicKey_powerFinishFromStart powerStart call.power scope separate
  have expandABI := expand_abi windows (publicKeyExpandEntry s) expanded.decoded.tailFrame
  have addr := (publicKeyEncode_bindings windows s initial.aligned bottom (fun i =>
      (publicKey_savedSlot_grants windows s initial.available initial.read initial.stable initial.write i).2)
        expandABI multiplied.abi).1
  have output : ∀ j : Fin 4, s.mem.canWrite ((publicKeyEncodeEntry windows s).readReg64 .x0 + BitVec.ofNat 64 (j.val * 8)) 8 = true :=
    addr.symm ▸ call.output
  have encoder := publicKey_encoderAdmissionFromPower initial encEntry powerEntry power call.encoder call.fieldMul call.freeze output
  have encoded := publicKey_encoderReturnFromAdmission data.geometry encEntry powerEntry power encoder addr
  have final := publicKey_tailFromEncoder initial encoder encoded
  exact ⟨initial.entry, initial.code, early.1, early.2.1, early.2.2.1, early.2.2.2.1, enter.1.keepsCode call.sha.expand,
    expanded.decoded, pointEntry.expandedPC, pointEntry.expandedText, pointEntry.sitePC, pointEntry.siteLive, multiplied.placement,
    encEntry.multipliedPC, encEntry.multipliedText, encEntry.sitePC, encEntry.siteLive, encoder.place,
    encoded.pc, final.text, final.pc, final.live, final.returned⟩

theorem publicKey_equalFromLinkedCaller {windows : Bool} {base : Word} {s t : Arm64.State}
    {seedS seedT : Vector UInt8 32}
    (linkedS : PublicKeyLinkedCaller windows base s) (linkedT : PublicKeyLinkedCaller windows base t)
    (a : PublicKeyStaticInputs windows base s seedS) (b : PublicKeyStaticInputs windows base t seedT)
    (scopeS : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (scopeT : ScopedPermissions (publicKeyScope windows base t) t.mem)
    (envS : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True))
    (envT : BorrowEnvironment (publicKeyScope windows base t) (fun _ => True))
    (stack : s.sp = t.sp) (src : s.readReg64 .x0 = t.readReg64 .x0)
    (dst : s.readReg64 .x1 = t.readReg64 .x1) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ events outS outT, LinkedSchedule envS 0 s events outS ∧ LinkedSchedule envT 0 t events outT ∧
      fieldAt outS (s.readReg64 .x1) = reference seedS ∧ fieldAt outT (t.readReg64 .x1) = reference seedT ∧
      PublicKeyABI s outS ∧ PublicKeyABI t outT ∧
      (∀ p, (publicKeyScope windows base s).shared p → outS.mem.cells p = s.mem.cells p) ∧
      (∀ p, (publicKeyScope windows base t).shared p → outT.mem.cells p = t.mem.cells p) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (publicKeyScope windows base t) (observedAccessEvent e)) :=
  publicKey_scheduledTraceFromCaller
    (publicKey_placementFromCaller linkedS a scopeS) (publicKey_placementFromCaller linkedT b scopeT)
    a b scopeS scopeT envS envT stack src dst lr

end Crypto.Ed25519.PublicKey.ARM64
