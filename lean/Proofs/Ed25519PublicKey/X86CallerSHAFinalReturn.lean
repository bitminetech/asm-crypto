import Proofs.Ed25519PublicKey.X86SHAFinalFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (frame_saved_memory frame_saved_outside savedBase)
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.Reference.SHA512Block (hashSeed)

structure CallerSHAFinalResult (windows : Bool) (base : Val) (auth : Authority) (s out emitted : Cpu)
    (seed : Vector UInt8 32) : Prop where
  path : LinkedPath windows base auth s out
  bytes : ∀ i : Fin 64, out.mem.read (s.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val) =
    (hashSeed seed)[i.val].toBitVec
  stack : out.regs.get .rsp = s.regs.get .rsp - 648#64
  live : out.ms = none
  link : out.rip = imageBase windows base .sha512 + 53#64
  memory : out.mem = emitted.mem

private theorem finalFrameLinkAddress (sp : Val) (j : Nat) :
    sp - 48#64 + BitVec.ofNat 64 (48 + j) = sp + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact congrArg (· + BitVec.ofNat 64 j) (BitVec.sub_add_cancel sp 48#64)

private theorem finalSaved_link {base auth final seed} (ready : CallerSHAZeroPad base auth final seed) :
    (finalSaved final).mem.readSize .q (final.regs.get .rsp) = final.mem.readSize .q (final.regs.get .rsp) := by
  have pushed := caller_enter_execution final 8#64 4 ready.marker.before.live
  rw [show finalSaved final = _ from pushed, (entered_caller_state final _ _).2.2.2, ← frame_saved_memory .entry final]
  apply Mem.readN_congr
  intro j fit
  change j < 8 at fit
  apply frame_saved_outside
  rw [savedBase, ← finalFrameLinkAddress (final.regs.get .rsp) j, BitVec.add_comm (final.regs.get .rsp - 48#64),
    BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem finalStoredLink (final : Cpu)
    (frame : ∀ i : Fin 56, (finalDigestStored final).mem.read (final.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (finalSaved final).mem.read (final.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val)) :
    (finalDigestStored final).mem.readSize .q (final.regs.get .rsp) =
      (finalSaved final).mem.readSize .q (final.regs.get .rsp) := by
  apply Mem.readN_congr
  intro j fit
  change j < 8 at fit
  rw [← finalFrameLinkAddress (final.regs.get .rsp) j]
  exact frame ⟨48 + j, by omega⟩

set_option maxRecDepth 32768 in
private theorem finishSHAFinal {windows base auth s out seed}
    (emitted : SHAEmitResult windows base auth s out seed)
    (entry : SHAFinalReturnMemory (imageBase windows base .shaFinal) auth out)
    (word : out.mem.readSize .q (out.regs.get .rsp + 56#64) =
      imageBase windows base .sha512 + 53#64) :
    CallerSHAFinalResult windows base auth s (run finalRestoreCode out) out seed := by
  have returned := seedSHAFinalReturn_fromMemory entry
  have next := LinkedPath.fromScalar (routine := .shaFinal) (fun _ => rfl) (SeedPath.fragment returned)
  have result := seedSHAFinalReturn_effect out entry.live entry.link
  refine ⟨emitted.path.trans next, fun i => ?_, ?_, result.2.2.2, result.2.2.1.trans word, result.1⟩
  · rw [show (run finalRestoreCode out).mem = _ from result.1]
    exact emitted.bytes i
  · rw [show (run finalRestoreCode out).regs.get .rsp = _ from result.2.1, emitted.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

private theorem finalRestoreAccess {windows base auth s out seed}
    (emitted : SHAEmitResult windows base auth s out seed)
    (pc : out.rip = imageBase windows base .shaFinal + 243#64)
    (word : out.mem.readSize .q (out.regs.get .rsp + 56#64) = imageBase windows base .sha512 + 53#64)
    (linkCanonical : canonical (imageBase windows base .sha512 + 53#64) = true)
    (savedRead : ∀ j < 56, canonical (s.regs.get .rsp - 704#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp - 704#64 + BitVec.ofNat 64 j))
    (code : CodeAuthority finalImage (imageBase windows base .shaFinal) auth)
    (bytes : loaded finalImage (imageBase windows base .shaFinal) s) :
    SHAFinalReturnMemory (imageBase windows base .shaFinal) auth out := by
  let addr := imageBase windows base .shaFinal
  obtain ⟨_, path⟩ := emitted.path
  have restore : SHAFinalReturnMemory addr auth out := by
    refine ⟨pc, path.keepsText bytes code, code, emitted.live, ?_, ?_⟩
    · rw [word]
      exact linkCanonical
    · intro j fit
      have stack : out.regs.get .rsp + 8#64 = s.regs.get .rsp - 704#64 := by
        rw [show out.regs.get .rsp = _ from emitted.stack]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [stack]
      exact savedRead j fit
  exact restore

private theorem finalReturnSlot (rootSP finalSP emitSP : Val)
    (finalStack : finalSP = rootSP - 656#64) (current : emitSP = rootSP - 712#64) :
    emitSP + 56#64 = finalSP := by
  rw [current, finalStack]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem finalEmitPC (done : Cpu) (addr : Val) (live : done.ms = none)
    (pc : done.rip = addr + 156#64) : (run finalEmitCode done).rip = addr + 243#64 := by
  rw [finalEmit_pc done live, pc, BitVec.add_assoc]
  rfl

private theorem finalOutputShift (rsp dest : Val)
    (destination : dest = rsp - 248#64) : dest = rsp - 656#64 + 408#64 := by
  rw [destination]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 32768 in
private theorem finalStoredReturnWord {base auth final seed linkAddress}
    (ready : CallerSHAZeroPad base auth final seed)
    (dispatch : SHAFinalCompressorDispatch base auth final)
    (data : OneBlockData (finalBlockEntry final))
    (context : final.regs.get .rdi = final.regs.get .rsp + 8#64)
    (callStack : (finalBlockEntry final).regs.get .rsp = final.regs.get .rsp - 64#64)
    (live : (finalCompressed final).ms = none)
    (dst : (finalCompressed final).regs.get .rbp = final.regs.get .rsp + 408#64)
    (apart : ∀ i j : Fin 8, 64 ≤
      (digestAddress (finalCompressed final) i.val + BitVec.ofNat 64 j.val - (finalCompressed final).regs.get .rbp).toNat)
    (enter : final.mem.readSize .q (final.regs.get .rsp) = linkAddress) :
    (finalDigestStored final).mem.readSize .q (final.regs.get .rsp) = linkAddress := by
  have kept := finalDigest_keepsFinalFrame ready dispatch data context callStack live dst apart
  exact (finalStoredLink final kept).trans ((finalSaved_link ready).trans enter)

private theorem wrapperPreludeLive {base auth s i tail} (p : WrapperAccess base auth s (i :: tail)) :
    s.ms = none := by cases p with | next first _ => exact first.live

set_option maxRecDepth 32768 in
private theorem wrapperFinalStoredLink {base auth sha} (d : SeedWrapperFinalDispatch base auth sha) :
    (wrapperFinalEntry sha).mem.readSize .q ((wrapperFinalEntry sha).regs.get .rsp) = base + 53#64 := by
  have live := wrapperPreludeLive d.prepare
  exact (congrArg (fun mem : Mem => mem.readSize .q ((wrapperFinalEntry sha).regs.get .rsp))
    (seedWrapper_finalEntryMemory d live)).trans (read64_write64 _ _ _)

private theorem shiftWordRead (mem : Mem) (a b link : Val) (pos : a = b)
    (saved : mem.readSize .q b = link) : mem.readSize .q a = link :=
  (congrArg (mem.readSize .q) pos).trans saved

attribute [local irreducible] finalCompressed finalDigestStored finalReturned blockReturned finalBlockEntry
  wrapperFinalEntry publicExpandEntry expandSHAEntry

set_option maxRecDepth 32768 in
private theorem finalReturnWordFromFrame {base auth s final seed linkAddress}
    (before : CallerSHAEmitPrefix base auth s final seed)
    (data : OneBlockData (finalBlockEntry final))
    (emitSP : (finalDigestStored final).regs.get .rsp = s.regs.get .rsp - 712#64)
    (enter : final.mem.readSize .q (final.regs.get .rsp) = linkAddress) :
    (finalDigestStored final).mem.readSize .q ((finalDigestStored final).regs.get .rsp + 56#64) = linkAddress := by
  let done := finalCompressed final
  generalize same : finalDigestStored final = out at emitSP ⊢
  have result : CallerSHAEmitRegisters s final done := callerSHAEmitRegisters before data
  have dst : done.regs.get .rbp = final.regs.get .rsp + 408#64 :=
    (finalOutputShift _ _ result.destination).trans (congrArg (· + 408#64) before.finalStack.symm)
  have apart (i j : Fin 8) : 64 ≤
      (digestAddress done i.val + BitVec.ofNat 64 j.val - done.regs.get .rbp).toNat :=
    digestOutputSeparate (s := done) result.sourceStack result.destination i j
  have preserved := finalStoredReturnWord before.ready before.dispatch data before.ctx before.blockStack result.live dst apart enter
  rw [same] at preserved
  exact shiftWordRead out.mem (out.regs.get .rsp + 56#64) (final.regs.get .rsp) linkAddress
    (finalReturnSlot (s.regs.get .rsp) (final.regs.get .rsp) (out.regs.get .rsp) before.finalStack emitSP) preserved

set_option maxRecDepth 8192 in
private theorem finalizeCallerSHAWithAccess {windows base auth s final seed}
    (input : CallerSHASeedCompression windows base auth s final seed)
    (before : CallerSHAEmitPrefix (imageBase windows base .shaFinal) auth s final seed)
    (emitted : CallerSHASeedEmit windows base auth s final seed)
    (enter : final.mem.readSize .q (final.regs.get .rsp) = imageBase windows base .sha512 + 53#64)
    (compressedPC : (finalCompressed final).rip = imageBase windows base .shaFinal + 156#64)
    (linkCanonical : canonical (imageBase windows base .sha512 + 53#64) = true)
    (savedRead : ∀ j < 56, canonical (s.regs.get .rsp - 704#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp - 704#64 + BitVec.ofNat 64 j))
    (code : CodeAuthority finalImage (imageBase windows base .shaFinal) auth)
    (bytes : loaded finalImage (imageBase windows base .shaFinal) s) :
    CallerSHAFinalResult windows base auth s (finalReturned final) (finalDigestStored final) seed ∧
      Nonempty (FinalAccess (imageBase windows base .shaFinal) auth (finalDigestStored final) finalRestoreCode) := by
  have data : OneBlockData (finalBlockEntry final) := input.block.link.data
  have live : (finalCompressed final).ms = none := (callerSHAEmitRegisters before data).live
  have pc : (finalDigestStored final).rip = imageBase windows base .shaFinal + 243#64 := by
    unfold finalDigestStored
    exact finalEmitPC (finalCompressed final) (imageBase windows base .shaFinal) live compressedPC
  have word := finalReturnWordFromFrame before data emitted.stack enter
  unfold CallerSHASeedEmit at emitted
  unfold finalReturned
  generalize same : finalDigestStored final = stored at emitted pc word ⊢
  have memory := finalRestoreAccess emitted pc word linkCanonical savedRead code bytes
  exact ⟨finishSHAFinal emitted memory word, ⟨seedSHAFinalReturn_fromMemory memory⟩⟩

set_option maxRecDepth 32768 in
theorem publicKeySHA_finalReturnedWithAccess {windows base auth s seed}
    (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (input : CallerSHASeedCompression windows base auth s
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed)
    (before : CallerSHAEmitPrefix (imageBase windows base .shaFinal) auth s
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed)
    (emitted : CallerSHASeedEmit windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed) :
    let final := wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))
    CallerSHAFinalResult windows base auth s (finalReturned final) (finalDigestStored final) seed ∧
      Nonempty (FinalAccess (imageBase windows base .shaFinal) auth (finalDigestStored final) finalRestoreCode) := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let addr := imageBase windows base .shaFinal
  have dispatch := publicKeySHA_finalDispatch caller seedData geometry
  have enter : (wrapperFinalEntry sha).mem.readSize .q ((wrapperFinalEntry sha).regs.get .rsp) =
      imageBase windows base .sha512 + 53#64 := wrapperFinalStoredLink dispatch.place
  generalize shape : wrapperFinalEntry sha = final at input before emitted enter ⊢
  have code : CodeAuthority finalImage addr auth := by
    change CodeAuthority finalImage (imageBase windows base .shaFinal) auth
    rw [← (wrapperOffsets windows base).2.2.1]
    exact caller.finalCode
  have bytes : loaded finalImage addr s := by
    change loaded finalImage (imageBase windows base .shaFinal) s
    rw [← (wrapperOffsets windows base).2.2.1]
    exact caller.finalBytes
  have compressedPC : (finalCompressed final).rip = addr + 156#64 := by
    unfold finalCompressed
    exact input.block.returnPC
  exact finalizeCallerSHAWithAccess input before emitted enter compressedPC
    (caller.copy.update.init.wrapperCode.code 53 (by decide +kernel)).1 caller.savedRead code bytes

set_option maxRecDepth 32768 in
theorem publicKeySHA_finalReturned {windows base auth s seed}
    (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (input : CallerSHASeedCompression windows base auth s
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed)
    (before : CallerSHAEmitPrefix (imageBase windows base .shaFinal) auth s
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed)
    (emitted : CallerSHASeedEmit windows base auth s (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) seed) :
    let final := wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))
    CallerSHAFinalResult windows base auth s (finalReturned final) (finalDigestStored final) seed :=
  (publicKeySHA_finalReturnedWithAccess caller seedData geometry input before emitted).1

end Crypto.Ed25519.PublicKey.X86_64
