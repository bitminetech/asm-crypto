import Proofs.Ed25519PublicKey.X86CallerExpandSuffix

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_word frame_saved_outside)
open Crypto.X86_64 (savedReg)
open Crypto.Reference.SHA512Block (hashSeed)
open Crypto.ARM64.Imported (address_delta)

private theorem callerFrameAddress (sp : Val) (j : Nat) :
    sp - 48#64 + BitVec.ofNat 64 j = sp - 128#64 + 8#64 + BitVec.ofNat 64 (72 + j) := by
  rw [BitVec.ofNat_add]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show -48#64 = -128#64 + (8#64 + BitVec.ofNat 64 72) from rfl]
  simp only [BitVec.add_assoc]

private theorem pushedLink (s : Cpu) :
    (pushedMemory s 6).readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [← frame_saved_memory .entry s]
  apply Mem.readN_congr
  intro j fit
  change j < 8 at fit
  apply frame_saved_outside
  have addr : s.regs.get .rsp + BitVec.ofNat 64 j =
      savedBase s + (48#64 + BitVec.ofNat 64 j) := by
    rw [savedBase, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [addr, address_delta, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem actualExpandCallerWord {base auth root}
    (entry : PublicKeyEntryMemory base auth root) :
    (publicExpandEntry root).mem.readSize .q ((publicExpandEntry root).regs.get .rsp) = base + 32#64 := by
  have p := publicKeyExpandCall_fromEntry entry
  have ran := seedCall_replays publicKeyImage base auth (publicExpandReady root) 27 publicExpandDisplacement
    (by decide) publicKey_decodes.2.2.1 p
  rw [show (publicExpandEntry root).mem.readSize .q ((publicExpandEntry root).regs.get .rsp) = _ from ran.returnWord,
    p.site, BitVec.add_assoc]
  rfl

private theorem expandSuffixFrame {s sha digest : Cpu}
    (shaSP : sha.regs.get .rsp = s.regs.get .rsp - 128#64)
    (through : ∀ i : Fin 128, digest.mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val) =
      sha.mem.read (sha.regs.get .rsp + 8#64 + BitVec.ofNat 64 i.val))
    (entered : ∀ j : Fin 56, sha.mem.read (savedBase s + BitVec.ofNat 64 j.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 j.val)) :
    ∀ j : Fin 56, digest.mem.read (savedBase s + BitVec.ofNat 64 j.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 j.val) := by
  intro j
  have preserved := through ⟨72 + j.val, by have h := j.isLt; omega⟩
  rw [shaSP, ← callerFrameAddress] at preserved
  exact preserved.trans (entered j)

private theorem expandRestoreWords {s digest : Cpu}
    (stable : ∀ i : Fin 56, digest.mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 i.val)) :
    (digest.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) ∧
    ∀ i : Fin 6, digest.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  constructor
  · suffices hold : digest.mem.readSize .q (s.regs.get .rsp) =
        (pushedMemory s 6).readSize .q (s.regs.get .rsp) from hold.trans (pushedLink s)
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    have addr : savedBase s + BitVec.ofNat 64 (48 + j) = s.regs.get .rsp + BitVec.ofNat 64 j := by
      rw [savedBase, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [← addr]
    exact stable ⟨48 + j, by omega⟩
  · intro i
    rw [← frame_saved_word .entry s i, frame_saved_memory]
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stable ⟨savedOffset i + j, by unfold savedOffset; have bound := i.isLt; omega⟩

private theorem expandFrameGap (sp : Val) (j : Nat) (fit : j < 56) (k : Fin 32) :
    sp - 120#64 + 72#64 + BitVec.ofNat 64 j ≠ sp + 8#64 + BitVec.ofNat 64 k.val := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  intro equal
  have h := congrArg (fun a : Val => a - sp) equal
  dsimp only at h
  rw [BitVec.add_comm sp, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at h
  let i : Fin 56 := ⟨j, fit⟩
  exact (show ∀ i : Fin 56, ∀ m : Fin 32,
    -120#64 + (72#64 + BitVec.ofNat 64 i.val) ≠ 8#64 + BitVec.ofNat 64 m.val from by decide +kernel)
    i k h

structure CallerExpandResult (windows : Bool) (base : Val) (auth : Authority) (root : Cpu)
    (seed : Vector UInt8 32) : Prop where
  path : LinkedPath windows base auth root (expandReturned windows (publicExpandEntry root))
  stack : (expandReturned windows (publicExpandEntry root)).regs.get .rsp = root.regs.get .rsp - 248#64
  pc : (expandReturned windows (publicExpandEntry root)).rip = base + 32#64
  live : (expandReturned windows (publicExpandEntry root)).ms = none
  saved : ∀ i : Fin 6, (expandReturned windows (publicExpandEntry root)).regs.get (savedReg i) =
    (publicExpandEntry root).regs.get (savedReg i)
  scalar : ∀ i : Fin 32, (expandReturned windows (publicExpandEntry root)).mem.read
    (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val) = (prunedBytes (hashSeed seed))[i.val].toBitVec
  rootFrame : ∀ i : Fin 48, (expandReturned windows (publicExpandEntry root)).mem.read
    (savedBase root + BitVec.ofNat 64 i.val) = (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val)
  suffix : Nonempty (ExpandAccess windows (imageBase windows base .expand) auth (expandDigest windows (publicExpandEntry root)) expandClamp) ∧
    Nonempty (ExpandAccess windows (imageBase windows base .expand) auth (expandClamped windows (publicExpandEntry root)) expandRestore)
  clampPC : (expandDigest windows (publicExpandEntry root)).rip = base + 1129#64
  clampDest : (expandDigest windows (publicExpandEntry root)).regs.get .rbx = root.regs.get .rsp - 248#64
  restorePC : (expandClamped windows (publicExpandEntry root)).rip = imageBase windows base .expand + 100#64
  restoreSP : (expandClamped windows (publicExpandEntry root)).regs.get .rsp =
    (publicExpandEntry root).regs.get .rsp - 120#64

private theorem topExpandArgs_control (s : Cpu) (live : s.ms = none) :
    let ready := run publicKeyExpandArgs s
    ready.mem = s.mem ∧ ready.regs.get .rsp = s.regs.get .rsp := by
  let a := step (Crypto.Poly1305.X86_64.move .rbx .rsi) s
  let b := step (Crypto.Poly1305.X86_64.move .rsi .rdi) a
  have first := Crypto.Poly1305.X86_64.move_effect s .rbx .rsi live
  have alive : a.ms = none := (congrArg Cpu.ms first).trans live
  have next := Crypto.Poly1305.X86_64.move_effect a .rsi .rdi alive
  have start : b.ms = none := (congrArg Cpu.ms next).trans alive
  change let ready := step ⟨.lea .q .rdi {base := some .rsp}, 4⟩ b
    ready.mem = _ ∧ ready.regs.get .rsp = _
  rw [step_lea .q .rdi _ start rfl, show b = _ from next, show a = _ from first]
  simp (config := {decide := true}) [Regs.get_set_ne]

set_option maxRecDepth 8192 in
private theorem rootExpandEntry_keepsSave {base auth root} (entry : PublicKeyEntryMemory base auth root)
    (i : Fin 48) :
    (publicExpandEntry root).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val) := by
  let ready := publicExpandReady root
  have opened := publicKeySaved_effect root entry.live
  have setup := topExpandArgs_control (publicSaved root) opened.1
  have call := publicKeyExpandCall_fromEntry entry
  have values := call_operands ready publicExpandDisplacement call.live call.canonical
  change (step (seedCall publicExpandDisplacement) ready).mem.read _ = _
  rw [values.2.2.2.2.2, show ready.mem = _ from setup.1, show ready.regs.get .rsp = _ from setup.2,
    opened.2.2.1, Regs.get_set_same, BitVec.sub_sub]
  apply Crypto.HMACSHA256.X86_64.store64_outside
  have address : savedBase root = root.regs.get .rsp - 256#64 + 208#64 := by
    simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [show 248#64 + 8#64 = 256#64 from rfl, address, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 208 = 208#64 from rfl,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
private theorem rootExpandSHAEntry_keepsSave {windows base auth root}
    (entry : CallerExpandMemory windows base auth root)
    (prelude : ExpandPrefixPlacement windows (base + 1040#64) auth (publicExpandEntry root))
    (source : ExpandDescriptorRead (publicExpandEntry root)) (i : Fin 48) :
    (expandSHAEntry windows (publicExpandEntry root)).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val) := by
  let before := publicExpandEntry root
  let p := savedBase root + BitVec.ofNat 64 i.val
  let j : Fin 304 := ⟨256 + i.val, by have := i.isLt; omega⟩
  have beforeStack := (publicKeyExpandEntry_fromMemory entry.top).stack
  have pos : p = savedBase before + BitVec.ofNat 64 j.val := by
    dsimp only [p, j]
    rw [savedBase, savedBase, show before.regs.get .rsp = _ from beforeStack, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-256#64), ← BitVec.add_assoc (-256#64 + -48#64)]
    rfl
  have hash := expandHashEntry_keepsCallerCells prelude source j
  rw [← pos] at hash
  have pushed : (pushedMemory before 6).read p = before.mem.read p := by
    rw [← frame_saved_memory .entry before]
    apply frame_saved_outside
    rw [pos, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    dsimp [j]
    omega
  exact hash.trans (pushed.trans (rootExpandEntry_keepsSave entry.top i))

private theorem hashCallShape (windows : Bool) (s : Cpu) :
    expandSHAEntry windows s = step (seedCall (hashOffset windows - 89#64)) (expandCallSite s) := rfl

private theorem digestShape (windows : Bool) (s : Cpu) :
    expandDigest windows s = wrapperReturned (expandSHAEntry windows s) := rfl

private theorem returnedShape (windows : Bool) (s : Cpu) :
    expandReturned windows s = run expandRestore (run expandClamp (expandDigest windows s)) := rfl

private theorem expandRegionBase (windows : Bool) (base : Val) :
    imageBase windows base .expand = base + 1040#64 := by
  cases windows <;> rfl

attribute [local irreducible] publicExpandEntry expandSHAEntry expandDigest expandReturned wrapperReturned

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem publicKeyExpand_fromSHA {windows base auth root seed}
    (entry : CallerExpandMemory windows base auth root)
    (geometry : CallerGeometry (x86Profile windows) base (root.regs.get .rsp) (root.regs.get .rdi) (root.regs.get .rsi))
    (sha : CallerSHAWrapperResult windows base auth root (expandSHAEntry windows (publicExpandEntry root)) seed)
    (write : ∀ j < 1416, canonical ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j))
    (read : ∀ j < 1416, canonical ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j) = true ∧
      auth.readable ((root.regs.get .rsp - 1416#64) + BitVec.ofNat 64 j)) :
    CallerExpandResult windows base auth root seed := by
  let before := publicExpandEntry root
  let start := expandSHAEntry windows before
  let digest := expandDigest windows before
  have e := publicKeyExpandEntry_fromMemory entry.top
  have pref := publicKeyExpandPrefix_placement entry
  have snapshot := publicExpand_seedSnapshot entry geometry
  have hash := expandHashEntry_data pref snapshot
  have called := call_operands (expandCallSite before) (hashOffset windows - 89#64) pref.call.live pref.call.canonical
  have shaResult : digest = wrapperReturned start := digestShape windows before
  have digestSaved : digest.regs.get .rbx = start.regs.get .rbx := by
    rw [shaResult]
    exact sha.saved ⟨0, by decide⟩
  have digestStack : digest.regs.get .rsp = start.regs.get .rsp + 8#64 := by
    rw [shaResult]
    exact sha.stack
  have digestLive : digest.ms = none := by rw [shaResult]; exact sha.live
  have digestPC : digest.rip = base + 1129#64 := by rw [shaResult]; exact sha.pc
  have digestBytes (j : Fin 64) :
      digest.mem.read (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 j.val) = (hashSeed seed)[j.val].toBitVec := by
    rw [shaResult]
    exact sha.bytes j
  have digestMemory (j : Fin 128) :
      digest.mem.read (start.regs.get .rsp + 8#64 + BitVec.ofNat 64 j.val) =
      start.mem.read (start.regs.get .rsp + 8#64 + BitVec.ofNat 64 j.val) := by
    rw [shaResult]
    exact sha.callerMemory j
  have digestPath : LinkedPath windows base auth root digest := by rw [shaResult]; exact sha.path
  have dst : clampOutput digest = root.regs.get .rsp - 248#64 := by
    change digest.regs.get .rbx = _
    have same : start.regs.get .rbx = (expandCallSite before).regs.get .rbx := by
      change (expandSHAEntry windows before).regs.get .rbx = _
      rw [hashCallShape]
      exact called.2.2.2.1
    rw [digestSaved, same, expandPrefix_destinationHeld before e.live]
    exact e.scalar
  have dStack : digest.regs.get .rsp = before.regs.get .rsp - 120#64 := by
    rw [digestStack, show start.regs.get .rsp = _ from hash.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have startSave := expandHashEntry_keepsSavedFrame pref snapshot.toExpandDescriptorRead
  have stable := expandSuffixFrame hash.stack digestMemory startSave
  have words : _ := expandRestoreWords stable
  have saveSP : digest.regs.get .rsp + 72#64 = savedBase before := by
    rw [dStack, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have loadLink : digest.mem.readSize .q (digest.regs.get .rsp + 72#64 + 48#64) = base + 32#64 := by
    rw [saveSP, savedBase, BitVec.sub_add_cancel]
    exact words.1.trans (actualExpandCallerWord entry.top)
  have scalarPos : clampOutput digest = before.regs.get .rsp + 8#64 := by
    rw [dst, e.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have data : ExpandSuffixData digest seed before (base + 32#64) :=
    ⟨fun j => by rw [dst]; exact digestBytes j, dStack, loadLink,
      (fun i => by rw [saveSP]; exact words.2 i),
      fun j h k => by rw [dStack, scalarPos]; exact expandFrameGap _ j h k⟩
  obtain ⟨_, path⟩ := digestPath
  have text := path.keepsText entry.linkedText entry.code
  have pc : digest.rip = imageBase windows base .expand + 89#64 := by
    rw [digestPC, expandRegionBase, BitVec.add_assoc]
    rfl
  have area : root.regs.get .rsp - 248#64 = root.regs.get .rsp - 1416#64 + BitVec.ofNat 64 1168 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have writeArea (j : Nat) (fit : j < 32) : canonical (digest.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      auth.writable (digest.regs.get .rbx + BitVec.ofNat 64 j) := by
    rw [show digest.regs.get .rbx = _ from dst, area, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write _ (by omega)
  have readArea (j : Nat) (fit : j < 32) : canonical (digest.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      auth.readable (digest.regs.get .rbx + BitVec.ofNat 64 j) := by
    rw [show digest.regs.get .rbx = _ from dst, area, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read _ (by omega)
  have saveArea : digest.regs.get .rsp + 72#64 = root.regs.get .rsp - 1416#64 + BitVec.ofNat 64 1112 := by
    rw [saveSP, savedBase, e.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have retRead (j : Nat) (fit : j < 56) : canonical (digest.regs.get .rsp + 72#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (digest.regs.get .rsp + 72#64 + BitVec.ofNat 64 j) := by
    rw [saveArea, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read _ (by omega)
  have canonicalLink : canonical (base + 32#64) = true := entry.top.code.code 32 (by decide +kernel) |>.1
  have clamp : ExpandClampMemory windows (imageBase windows base .expand) auth digest := by
    rw [expandRegionBase]
    exact ⟨text, entry.code, (expandRegionBase windows base) ▸ pc, digestLive, readArea, writeArea⟩
  have suffix := expandSuffix_fromMemory clamp data canonicalLink retRead
  have shape := returnedShape windows before
  refine ⟨shape.symm ▸ LinkedPath.trans ⟨_, path⟩ suffix.path, ?_, ?_, ?_, (fun i => ?_), (fun j => ?_), (fun i => ?_), ⟨suffix.clamp, suffix.restore⟩, digestPC, dst,
    suffix.restorePC, suffix.restoreSP.trans dStack⟩
  · rw [shape, suffix.stack, e.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [shape]
    exact suffix.ret
  · rw [shape]
    exact suffix.live
  · rw [shape]
    exact suffix.registers i
  · rw [shape, ← dst]
    exact suffix.scalar j
  · let p := savedBase root + BitVec.ofNat 64 i.val
    have away : 32 ≤ (p - clampOutput digest).toNat := by
      rw [dst]
      have place : savedBase root = root.regs.get .rsp - 248#64 + 200#64 := by
        simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      dsimp only [p]
      rw [place, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 200 = 200#64 from rfl, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    have low : p ≠ clampOutput digest := by
      intro hit
      rw [hit, BitVec.sub_self] at away
      exact (by decide : ¬ 32 ≤ (0#64).toNat) away
    have high : p ≠ clampOutput digest + 31#64 := by
      intro hit
      rw [hit, address_delta] at away
      exact (by decide : ¬ 32 ≤ (31#64).toNat) away
    rw [shape, suffix.memory, clamp_keeps_byte digestLive p low high, shaResult]
    exact (sha.outerMemory i).trans (rootExpandSHAEntry_keepsSave entry pref snapshot.toExpandDescriptorRead i)

end Crypto.Ed25519.PublicKey.X86_64
