import Proofs.Ed25519PublicKey.X86SHAWrapperAfterFinal

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset frame_saved_memory frame_saved_word frame_saved_outside)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Reference.SHA512Block (hashSeed)

structure CallerSHAWrapperResult (windows : Bool) (base : Val) (auth : Authority) (root sha : Cpu)
    (seed : Vector UInt8 32) : Prop where
  path : LinkedPath windows base auth root (wrapperReturned sha)
  bytes : ∀ i : Fin 64, (wrapperReturned sha).mem.read (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val) =
    (hashSeed seed)[i.val].toBitVec
  stack : (wrapperReturned sha).regs.get .rsp = sha.regs.get .rsp + 8#64
  pc : (wrapperReturned sha).rip = base + 1129#64
  live : (wrapperReturned sha).ms = none
  saved : ∀ i : Fin 6, (wrapperReturned sha).regs.get (savedReg i) = sha.regs.get (savedReg i)
  callerMemory : ∀ i : Fin 128,
    (wrapperReturned sha).mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val) =
    sha.mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val)
  outerMemory : ∀ i : Fin 48, (wrapperReturned sha).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
    sha.mem.read (savedBase root + BitVec.ofNat 64 i.val)
  ret : Nonempty (WrapperAccess (imageBase windows base .sha512) auth (wrapperFinalized sha) wrapperRestore)

private theorem wrapperLinkWord {windows base auth expand} (p : ExpandPrefixPlacement windows base auth expand) :
    (expandSHAEntry windows expand).mem.readSize .q ((expandSHAEntry windows expand).regs.get .rsp) = base + 89#64 := by
  have actual := machineSeedCall_replays expandDecode (expandImage windows)
    base auth (expandCallSite expand) 84 (hashOffset windows - 89#64) (by decide)
    (expand_decodes windows).2.2.2.2.1 p.call
  rw [show (expandSHAEntry windows expand).mem.readSize .q ((expandSHAEntry windows expand).regs.get .rsp) =
    _ from actual.returnWord, p.call.site, BitVec.add_assoc]
  rfl

private theorem atLink (sp : Val) (j : Nat) :
    sp - 48#64 + BitVec.ofNat 64 (48 + j) = sp + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem wrapperSiteLink {base auth sha} (admit : SeedWrapperInitMemory base auth sha) :
    (wrapperInitSite sha).mem.readSize .q (sha.regs.get .rsp) = sha.mem.readSize .q (sha.regs.get .rsp) := by
  rw [wrapperInitSite_memory sha admit.live, ← frame_saved_memory .entry sha]
  apply Mem.readN_congr
  intro j fit
  apply frame_saved_outside
  rw [savedBase, ← atLink (sha.regs.get .rsp) j, BitVec.add_comm (sha.regs.get .rsp - 48#64),
    BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change j < 8 at fit; omega)]
  omega

private theorem wrapperFrameWords {sha out : Cpu}
    (stable : ∀ i : Fin 56, out.mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val)) :
    (∀ i : Fin 6, out.mem.readSize .q (savedBase sha + BitVec.ofNat 64 (savedOffset i)) =
      (wrapperInitSite sha).mem.readSize .q (savedBase sha + BitVec.ofNat 64 (savedOffset i))) ∧
      out.mem.readSize .q (sha.regs.get .rsp) = (wrapperInitSite sha).mem.readSize .q (sha.regs.get .rsp) := by
  constructor
  · intro i
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stable ⟨savedOffset i + j, by unfold savedOffset; have := i.isLt; omega⟩
  · apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    rw [← atLink (sha.regs.get .rsp) j]
    exact stable ⟨48 + j, by omega⟩

private theorem copyWrapperFrame {sha final stored out : Cpu} (mem : out.mem = stored.mem)
    (address : final.regs.get .rsp + 224#64 = sha.regs.get .rsp - 48#64)
    (before : ∀ i : Fin 184, final.mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val))
    (after : ∀ i : Fin 184, stored.mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val) =
      final.mem.read (final.regs.get .rsp + 224#64 + BitVec.ofNat 64 i.val)) (i : Fin 184) :
    out.mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  rw [mem]
  have saved := after i
  rw [address] at saved
  exact saved.trans (before i)

private theorem wrapperDestinationRange (sp dst finalSP : Val)
    (d : dst = sp - 248#64) (f : finalSP = sp - 656#64) : dst = finalSP + 408#64 := by
  rw [d, f]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
private theorem wrapperFrameStable {windows base auth root sha final seed}
    (before : CallerSHAEmitPrefix (imageBase windows base .shaFinal) auth root final seed)
    (stage : CallerSHASeedCompression windows base auth root final seed)
    (entered : CallerSHAFinalFacts root sha final)
    (finished : CallerSHAFinalResult windows base auth root (finalReturned final) (finalDigestStored final) seed)
    (stack : final.regs.get .rsp = sha.regs.get .rsp - 272#64)
    (i : Fin 184) :
    (finalReturned final).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) := by
  let step := finalCompressed final
  have mem := finished.memory
  generalize same : finalReturned final = out at mem ⊢
  have geom : CallerSHAEmitRegisters root final step := callerSHAEmitRegisters before stage.block.link.data
  have dst := wrapperDestinationRange _ _ _ geom.destination before.finalStack
  have aligned : final.regs.get .rsp + 224#64 = sha.regs.get .rsp - 48#64 := by
    rw [stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have protect := finalDigest_keepsWrapperFrame before.ready before.dispatch stage.block.link.data before.ctx
    before.blockStack geom.live dst (digestOutputSeparate geom.sourceStack geom.destination)
  exact copyWrapperFrame mem aligned entered.frame protect i

set_option maxRecDepth 8192 in
private theorem wrapperOuterStable {windows base auth root sha final seed}
    (before : CallerSHAEmitPrefix (imageBase windows base .shaFinal) auth root final seed)
    (stage : CallerSHASeedCompression windows base auth root final seed)
    (entered : CallerSHAFinalFacts root sha final)
    (finished : CallerSHAFinalResult windows base auth root (finalReturned final) (finalDigestStored final) seed)
    (openFrame : SeedWrapperInitMemory (imageBase windows base .sha512) auth sha)
    (stack : final.regs.get .rsp = sha.regs.get .rsp - 272#64)
    (shaSP : sha.regs.get .rsp = root.regs.get .rsp - 384#64) (i : Fin 48) :
    (finalReturned final).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      sha.mem.read (savedBase root + BitVec.ofNat 64 i.val) := by
  let step := finalCompressed final
  let j : Fin 432 := ⟨384 + i.val, by have := i.isLt; omega⟩
  let p := savedBase root + BitVec.ofNat 64 i.val
  have geom : CallerSHAEmitRegisters root final step := callerSHAEmitRegisters before stage.block.link.data
  have dst := wrapperDestinationRange _ _ _ geom.destination before.finalStack
  have aligned : final.regs.get .rsp + 224#64 = sha.regs.get .rsp - 48#64 := by
    rw [stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have atOuter : p = sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 j.val := by
    dsimp only [p, j]
    rw [shaSP, savedBase, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-48#64), ← BitVec.add_assoc (-384#64)]
    rfl
  have initial := entered.outer i
  change final.mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 j.val) = _ at initial
  rw [← atOuter] at initial
  have endBytes := finalDigest_keepsCallerCells before.ready before.dispatch stage.block.link.data before.ctx
    before.blockStack geom.live dst (digestOutputSeparate geom.sourceStack geom.destination) j (Or.inr (by dsimp [j]; omega))
  rw [aligned, ← atOuter] at endBytes
  have savedGap : 48 ≤ (p - savedBase sha).toNat := by
    rw [atOuter, savedBase, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    dsimp [j]
    omega
  have savedBaseMemory : (wrapperInitSite sha).mem.read p = sha.mem.read p := by
    rw [wrapperInitSite_memory sha openFrame.live, ← frame_saved_memory .entry sha]
    exact frame_saved_outside .entry sha p savedGap
  have mem := finished.memory
  rw [mem]
  exact endBytes.trans (initial.trans savedBaseMemory)

set_option maxRecDepth 8192 in
private theorem finishWrapper {windows base auth root sha out emitted seed}
    (finished : CallerSHAFinalResult windows base auth root out emitted seed)
    (shape : wrapperFinalized sha = out)
    (stage : SHAWrapperReturnMemory (imageBase windows base .sha512) auth out)
    (stack : out.regs.get .rsp = sha.regs.get .rsp - 264#64)
    (link : out.mem.readSize .q (out.regs.get .rsp + 264#64) = base + 1129#64)
    (saved : ∀ i : Fin 6, out.mem.readSize .q (savedBase sha + BitVec.ofNat 64 (savedOffset i)) =
      sha.regs.get (savedReg i))
    (memory : ∀ i : Fin 128,
      out.mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val) =
      sha.mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val))
    (outer : ∀ i : Fin 48, out.mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      sha.mem.read (savedBase root + BitVec.ofNat 64 i.val)) :
    CallerSHAWrapperResult windows base auth root sha seed := by
  have leave := seedSHAWrapperReturn_fromMemory stage
  have result := seedSHAWrapperReturn_effect _ stage.live stage.link
  have path := finished.path.trans (LinkedPath.fromScalar (routine := .sha512) (fun _ => rfl) (SeedPath.fragment leave))
  have finish : wrapperReturned sha = run wrapperRestore out := congrArg (run wrapperRestore) shape
  refine ⟨finish.symm ▸ path, fun i => ?_, ?_, ?_, ?_, (fun i => ?_), (fun i => ?_), (fun i => ?_), ⟨shape.symm ▸ leave⟩⟩
  · rw [finish, result.mem]
    exact finished.bytes i
  · rw [finish, result.stack, stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [finish, result.pc]
    exact link
  · rw [finish]
    exact result.live
  · have pos (sp : Val) : sp - 264#64 + 216#64 = sp - 48#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [finish, result.saved, stack, pos]
    exact saved i
  · rw [finish, result.mem]
    exact memory i

  · rw [finish, result.mem]
    exact outer i

private theorem callerWrapperArea {root out : Cpu} {auth : Authority}
    (sp : out.regs.get .rsp = root.regs.get .rsp - 648#64)
    (read : ∀ j < 1416, canonical ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    ∀ j < 56, canonical (out.regs.get .rsp + 216#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (out.regs.get .rsp + 216#64 + BitVec.ofNat 64 j) := by
  intro j fit
  have area : out.regs.get .rsp + 216#64 = root.regs.get .rsp - 1416#64 + BitVec.ofNat 64 984 := by
    rw [sp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [area, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact read _ (by omega)

set_option maxRecDepth 8192 in
private theorem restoreWrapperFromFrame {windows base auth root sha out emitted seed}
    (finished : CallerSHAFinalResult windows base auth root out emitted seed)
    (shape : wrapperFinalized sha = out)
    (openFrame : SeedWrapperInitMemory (imageBase windows base .sha512) auth sha)
    (savedLayout : out.regs.get .rsp = sha.regs.get .rsp - 264#64)
    (frame : ∀ i : Fin 184, out.mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val) =
      (wrapperInitSite sha).mem.read (sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 i.val))
    (outer : ∀ i : Fin 48, out.mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      sha.mem.read (savedBase root + BitVec.ofNat 64 i.val))
    (originalLink : sha.mem.readSize .q (sha.regs.get .rsp) = base + 1129#64)
    (canonicalLink : canonical (base + 1129#64) = true)
    (code : CodeAuthority wrapperImage (imageBase windows base .sha512) auth)
    (text : loaded wrapperImage (imageBase windows base .sha512) root)
    (stackRead : ∀ j < 1416, canonical ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    CallerSHAWrapperResult windows base auth root sha seed := by
  have words := wrapperFrameWords (fun i => frame (i.castLE (by decide)))
  have memory (i : Fin 128) :
      out.mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val) =
      sha.mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val) := by
    let j : Fin 184 := ⟨56 + i.val, by have fit := i.isLt; omega⟩
    have value := frame j
    have address : sha.regs.get .rsp - 48#64 + BitVec.ofNat 64 j.val =
        sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val := by
      dsimp [j]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 56 = 48#64 + 8#64 from rfl,
        ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [address] at value
    rw [value, wrapperInitSite_memory sha openFrame.live, ← frame_saved_memory .entry sha]
    apply frame_saved_outside
    rw [← address, savedBase, BitVec.add_comm _ (BitVec.ofNat 64 j.val), BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have fit := j.isLt; omega)]
    change 48 ≤ 56 + i.val
    omega
  have corr (i : Fin 6) : out.mem.readSize .q (savedBase sha + BitVec.ofNat 64 (savedOffset i)) =
      sha.regs.get (savedReg i) := by
    have saved := words.1 i
    rw [wrapperInitSite_memory sha openFrame.live, ← frame_saved_memory .entry sha, frame_saved_word] at saved
    exact saved
  have link : out.mem.readSize .q (out.regs.get .rsp + 264#64) = base + 1129#64 := by
    rw [savedLayout, BitVec.sub_add_cancel]
    exact words.2.trans ((wrapperSiteLink openFrame).trans originalLink)
  obtain ⟨_, trace⟩ := finished.path
  have ready : SHAWrapperReturnMemory (imageBase windows base .sha512) auth out :=
    ⟨finished.link, trace.keepsText text code, code, finished.live, link.symm ▸ canonicalLink,
      callerWrapperArea finished.stack stackRead⟩
  exact finishWrapper finished shape ready savedLayout link corr memory outer

private theorem wrapperOutputShape (sha : Cpu) : wrapperFinalized sha = finalReturned (wrapperFinalEntry sha) := rfl

attribute [local irreducible] wrapperFinalized finalReturned finalDigestStored wrapperFinalEntry expandSHAEntry publicExpandEntry

private theorem wrapperFinalStackBridge {root sha final : Cpu}
    (finalSP : final.regs.get .rsp = root.regs.get .rsp - 656#64)
    (shaSP : sha.regs.get .rsp = root.regs.get .rsp - 384#64) :
    final.regs.get .rsp = sha.regs.get .rsp - 272#64 := by
  rw [finalSP, shaSP, BitVec.sub_sub]
  rfl

private theorem wrapperReturnStackBridge {root sha out : Cpu}
    (outSP : out.regs.get .rsp = root.regs.get .rsp - 648#64)
    (shaSP : sha.regs.get .rsp = root.regs.get .rsp - 384#64) :
    out.regs.get .rsp = sha.regs.get .rsp - 264#64 := by
  rw [outSP, shaSP, BitVec.sub_sub]
  rfl

set_option maxRecDepth 8192 in
theorem publicKeySHA_wrapperReturned {windows base auth root seed}
    (caller : CallerSHAFinalMemory windows base auth root)
    (seedData : CallerHashSeed windows root seed)
    (geometry : Crypto.Ed25519.PublicKey.CallerGeometry (x86Profile windows) base (root.regs.get .rsp)
      (root.regs.get .rdi) (root.regs.get .rsi))
    (iv : CallerSHAInitialWords windows base auth root)
    (stage : CallerSHASeedCompression windows base auth root
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry root))) seed)
    (before : CallerSHAEmitPrefix (imageBase windows base .shaFinal) auth root
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry root))) seed)
    (finished : CallerSHAFinalResult windows base auth root
      (wrapperFinalized (expandSHAEntry windows (publicExpandEntry root)))
      (finalDigestStored (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry root)))) seed)
    (read : ∀ j < 1416, canonical ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    CallerSHAWrapperResult windows base auth root (expandSHAEntry windows (publicExpandEntry root)) seed := by
  let sha := expandSHAEntry windows (publicExpandEntry root)
  let callerInit := caller.copy.update.init
  let expand := callerInit.expand
  have data : CallerSHAFinalFacts root sha (wrapperFinalEntry sha) :=
    publicKeySHA_finalEnteredFacts caller seedData geometry iv
  have init := publicKeySHAInit_memory callerInit seedData
  have opened : sha.regs.get .rsp = root.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory expand.top).stack, BitVec.sub_sub]
    rfl
  have link : sha.mem.readSize .q (sha.regs.get .rsp) = base + 1129#64 := by
    have e := wrapperLinkWord (publicKeyExpandPrefix_placement expand)
    rw [BitVec.add_assoc] at e
    exact e
  have canonicalLink : canonical (base + 1129#64) = true := by
    have allowed := (expand.code.code 89 (by cases windows <;> decide +kernel)).1
    rw [BitVec.add_assoc] at allowed
    exact allowed
  rw [wrapperOutputShape] at finished
  generalize same : wrapperFinalEntry sha = final at stage before data finished
  have start := wrapperFinalStackBridge before.finalStack opened
  have savedLayout := wrapperReturnStackBridge finished.stack opened
  have frame := wrapperFrameStable before stage data finished start
  have exterior := wrapperOuterStable before stage data finished init start opened
  have route : wrapperFinalized sha = finalReturned final :=
    (wrapperOutputShape sha).trans (congrArg finalReturned same)
  exact restoreWrapperFromFrame finished route init savedLayout frame exterior link canonicalLink callerInit.wrapperCode
    callerInit.wrapperBytes read

end Crypto.Ed25519.PublicKey.X86_64
