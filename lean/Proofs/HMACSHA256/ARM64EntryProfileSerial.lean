import Proofs.HMACSHA256.ARM64EntryProfileGrants
import Proofs.HMACSHA256.ARM64EntryPlatform
import Proofs.HMACSHA256.ARM64FinishSchedule
import Proofs.HMACSHA256.ARM64EntryPublic

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.ARM64.CallFrame (State)
open KeyProfile (System armKey)
open FinishProfile (armFinish)

set_option maxRecDepth 8192
set_option maxHeartbeats 11000000

structure ProfileEntryResult (fast : Bool) (s out : Arm64.State) (keyValue message : ByteList) (capacity : Nat) : Prop where
  status : out.readReg64 .x0 = BitVec.ofNat 64 (hmacSha256 keyValue message capacity).status
  sp : out.sp = s.sp
  link : out.pc = s.readReg64 .lr
  live : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : FinishPlatform s out
  smallFrame : capacity < hmacScratchRequired message →
    ∀ p, ¬ (entrySaved s).Contains p → out.mem.cells p = s.mem.cells p
  mac : hmacScratchRequired message ≤ capacity →
    memoryBytes32 out.mem (s.readReg64 .x3) = (EthLib.Cryptography.Hash.Hmac.hmac32 keyValue.bytes message.bytes).map UInt8.toBitVec
  scratch : hmacScratchRequired message ≤ capacity →
    EncodedByteList out.mem (s.readReg64 .x2 + 8#64) (hmacInner message (hmacKey keyValue) capacity)
  frame : ∀ p, ¬ (profileEntryFrame fast s).Contains p →
    ¬ (⟨s.readReg64 .x2 + 8#64, 88 + message.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac s).Contains p → out.mem.cells p = s.mem.cells p


abbrev EntryLocal (base : Addr) := RoutineLocalSteps (programAt entry (routineAddress base entry))

structure NestedScope (inner outer : BorrowScope) : Prop where
  readable : ∀ p, inner.protected p → outer.protected p
  writable : ∀ p, inner.exclusive p → outer.exclusive p

structure EntryKeyArguments (base : Addr) (s called : Arm64.State) : Prop where
  stack : called.sp = s.sp - 160#64
  source : called.readReg64 .x0 = s.readReg64 .x0
  dest : called.readReg64 .x1 = s.sp - 160#64 + 96#64
  link : called.readReg64 .lr = routineAddress base entry + 0x54#64

structure EntryFinishArguments (base : Addr) (s called : Arm64.State) : Prop where
  pc : called.pc = routineAddress base finish
  stack : called.sp = s.sp - 160#64
  source : called.readReg64 .x0 = s.readReg64 .x2 + 8#64
  keyBlock : called.readReg64 .x1 = s.sp - 160#64 + 96#64
  dest : called.readReg64 .x2 = s.readReg64 .x3
  link : called.readReg64 .lr = routineAddress base entry + 0x110#64

structure EntryCopyArguments (base : Addr) (s copying : Arm64.State) : Prop where
  pc : copying.pc = routineAddress base entry + 0x54#64
  stack : copying.sp = s.sp - 160#64
  message : copying.readReg64 .x20 = s.readReg64 .x1
  scratch : copying.readReg64 .x21 = s.readReg64 .x2

inductive ProfileEntrySerial (fast : Bool) (os : System) (base : Addr)
    (s : State) (keyValue message : ByteList) (keyExtent capacity : Nat)
    (authority : Authority) (scope : BorrowScope) : List InstructionObservation → State → Prop where
  | small {out : State}
      (short : capacity < hmacScratchRequired message)
      (localRun : EntryLocal base s.cpu
        (entryPrefixEvents base s.cpu capacity message.bytes.size ++ entryReturnEvents base s.cpu) out.cpu)
      (control : out.fpcr = s.fpcr) :
      ProfileEntrySerial fast os base s keyValue message keyExtent capacity authority scope
        (entryPrefixEvents base s.cpu capacity message.bytes.size ++ entryReturnEvents base s.cpu) out
  | full {keyStart keyOut finishStart finishBodyOut finishOut out : State}
      {keyTrace innerTrace : List InstructionObservation}
      (enough : hmacScratchRequired message ≤ capacity)
      (enter : EntryLocal base s.cpu
        (entryPrefixEvents base s.cpu capacity message.bytes.size ++ entryKeyCallEvents base (s.cpu.sp - 160#64)) keyStart.cpu)
      (enterControl : keyStart.fpcr = s.fpcr)
      (keyArguments : EntryKeyArguments base s.cpu keyStart.cpu)
      (keyLive : keyStart.cpu.status = .Running)
      (keyRun : EntryKeyPath fast os (routineAddress base key) keyStart keyValue keyExtent authority keyTrace keyOut)
      (keyOwned : ∀ e ∈ keyTrace, CallAccess scope (observedAccessEvent e))
      (keyFrame : ∀ p, ¬ scope.exclusive p → keyOut.cpu.mem.cells p = keyStart.cpu.mem.cells p)
      (keyOutLive : keyOut.cpu.status = .Running)
      (copyArguments : EntryCopyArguments base s.cpu keyOut.cpu)
      (copyTrace : InnerTrace base keyOut.cpu message innerTrace)
      (inner : EntryLocal base keyOut.cpu
        (innerTrace ++ entryFinishCallEvents base (s.cpu.sp - 160#64)) finishStart.cpu)
      (innerControl : finishStart.fpcr = keyOut.fpcr)
      (finishArguments : EntryFinishArguments base s.cpu finishStart.cpu)
      (finishCaller : ProfileFinishCaller fast os (routineAddress base finish) finishStart.cpu
        (hmacInner message (hmacKey keyValue) capacity) (hmacKey keyValue) (capacity - 8) authority)
      (finishBody : ProfileFinishBody fast os (routineAddress base finish)
        ⟨enteredState finishStart.cpu 224#64, finishStart.fpcr⟩ finishBodyOut
        (hmacInner message (hmacKey keyValue) capacity) (hmacKey keyValue))
      (finishScope : NestedScope (profileFinishScope fast os (routineAddress base finish) finishStart.cpu (capacity - 8)) scope)
      (finishRun : FinishSerialSteps fast os (routineAddress base finish) finishStart finishBody.trace finishOut)
      (finishFrame : ∀ p, ¬ scope.exclusive p → finishOut.cpu.mem.cells p = finishStart.cpu.mem.cells p)
      (finishLive : finishOut.cpu.status = .Running)
      (exit : EntryLocal base finishOut.cpu
        (entrySuccessEvents base (s.cpu.sp - 160#64) ++ entryReturnEvents base s.cpu) out.cpu)
      (exitControl : out.fpcr = finishOut.fpcr) :
      ProfileEntrySerial fast os base s keyValue message keyExtent capacity authority scope
        ((entryPrefixEvents base s.cpu capacity message.bytes.size ++ entryKeyCallEvents base (s.cpu.sp - 160#64)) ++
          keyTrace ++ (innerTrace ++ entryFinishCallEvents base (s.cpu.sp - 160#64)) ++ finishBody.trace ++
          (entrySuccessEvents base (s.cpu.sp - 160#64) ++ entryReturnEvents base s.cpu)) out

private theorem preserve_image {m next : Arm64.Memory} {p : Arm64.Program}
    (before : p.CodeLoaded m)
    (same : ∀ i < p.code.length, next.cells (p.base + BitVec.ofNat 64 i) = m.cells (p.base + BitVec.ofNat 64 i)) :
    p.CodeLoaded next := by
  obtain ⟨aligned, fits, atByte⟩ := codeLoaded_iff.mp before
  apply codeLoaded_iff.mpr
  refine ⟨aligned, fits, ?_⟩
  intro i hi
  have bytes := atByte i hi
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, same i hi] using bytes

theorem profile_entry_serial (fast : Bool) (os : System) (base : Addr) (start : State)
    (keyValue message : ByteList) (keyExtent messageExtent capacity : Nat) (authority : Authority)
    (g : ProfileEntryCaller fast os base start.cpu keyValue message keyExtent messageExtent capacity authority) :
    ∃ out events, ProfileEntrySerial fast os base start keyValue message keyExtent capacity authority
        (profileEntryScope fast os base start.cpu keyExtent messageExtent capacity) events out ∧
      ProfileEntryResult fast start.cpu out.cpu keyValue message capacity ∧ out.fpcr = start.fpcr := by
  let s := start.cpu
  let work := profileEntryFrame fast s
  let spills := entrySaved s
  let block := regionSlice work (profileEntryFrameBytes fast - 64) 64
  let keyWork := regionSlice work (profileEntryFrameBytes fast - 160 - profileKeyFrameBytes fast) (profileKeyFrameBytes fast)
  let finishWork := regionSlice work 0 (finishSHALower fast + 224)
  let scratch := entryScratch s capacity
  let innerRegion := regionSlice scratch 8 (capacity - 8)
  let written := regionSlice scratch 8 (88 + message.bytes.size)
  let k0 := hmacKey keyValue
  let inner := hmacInner message k0 capacity
  have workValid : work.Valid := g.frameValid
  have workFit (off n : Nat) (fits : off + n ≤ profileEntryFrameBytes fast) : off + n ≤ work.bytes := fits
  have low := g.guard.available
  have reserve : ∀ n ≤ profileEntryFrameBytes fast - 160, n ≤ (s.sp - 160#64).toNat := by
    intro n h
    rw [BitVec.toNat_sub_of_le (by exact low)]
    change n ≤ s.sp.toNat - 160
    have bound : profileEntryFrameBytes fast ≤ s.sp.toNat := g.available
    omega
  have keyFits : profileKeyFrameBytes fast ≤ profileEntryFrameBytes fast - 160 := by cases fast <;> decide
  have finishFits : finishSHALower fast + 224 = profileEntryFrameBytes fast - 160 := by
    unfold profileEntryFrameBytes
    omega
  have blockFits : profileEntryFrameBytes fast - 64 + 64 ≤ work.bytes := by
    apply workFit
    have := profile_entry_frame_min fast
    omega
  have keyWorkFits : profileEntryFrameBytes fast - 160 - profileKeyFrameBytes fast + profileKeyFrameBytes fast ≤ work.bytes := by
    apply workFit
    omega
  have finishWorkFits : 0 + (finishSHALower fast + 224) ≤ work.bytes := by
    apply workFit
    omega
  have blockValid : block.Valid := regionSlice_valid _ _ _ workValid blockFits
  have inBlock (p : Addr) (h : block.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid blockFits p h
  have inKeyStack (p : Addr) (h : keyWork.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid keyWorkFits p h
  have inFinishStack (p : Addr) (h : finishWork.Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ workValid finishWorkFits p h
  have insideInner (p : Addr) (h : innerRegion.Contains p) : scratch.Contains p :=
    regionSlice_inside _ _ _ g.scratchValid (by change _ ≤ capacity; have := g.capacityMin; omega) p h
  have blockBase : block.base = s.sp - 160#64 + 96#64 :=
    (congrArg Region.base (profile_entry_block fast s)).symm
  have spillsEq : spills = regionSlice work (profileEntryFrameBytes fast - 160) 96 :=
    profile_entry_spill fast s
  have spillsFit : profileEntryFrameBytes fast - 160 + 96 ≤ work.bytes := by
    apply workFit
    have := profile_entry_frame_min fast
    omega
  have spillsValid : spills.Valid := by
    rw [spillsEq]
    exact regionSlice_valid _ _ _ workValid spillsFit
  have inSpill (p : Addr) (h : spills.Contains p) : work.Contains p := g.spillInside p h
  have stackRead (i : Fin 12) : s.mem.canRead (s.sp - 160#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    caller_region_read _ spills spillsValid (fun p h => (g.stackRead p (inSpill p h)).2)
      (8 * i.val) 8 (by change _ ≤ 96; have := i.isLt; omega)
  have frameAlign : (s.sp - 160#64).toNat % 16 = 0 := stackRegion_aligned s.sp 160 g.aligned (by decide) low
  have mask := stack_mask (s.sp - 160#64) frameAlign
  have msgMin : 24 ≤ messageExtent := by have := g.messageLayout.1; have := g.messageLayout.2.2.1; have := g.messageFits; omega
  obtain ⟨checked, ⟨front⟩⟩ := entry_prefix_from_guard base s messageExtent capacity message.bytes.size
    g.guard g.capacityMin msgMin g.capacityBound (by have := g.messageLength; omega) g.capacityAt g.messageEncoded.count
    g.pc g.live g.loaded
  have localFront := front.execution.entry_local front.live (entry_prefix_local base s capacity message.bytes.size g.pc)
  by_cases short : capacity < hmacScratchRequired message
  · have endPC : checked.pc = routineAddress base entry + 0x114#64 := by
      rw [front.pc, if_pos (show capacity < 96 + message.bytes.size from short)]
    have aligned : checked.spAligned = true := by simp [Arm64.State.spAligned, front.sp, mask]
    obtain ⟨out, ret, status, sp, link, running, regs, memory⟩ :=
      entry_return base s checked (front.execution.keeps_code _ g.loaded) endPC front.live
        front.sp aligned (fun i => by rw [front.sp]; exact front.execution.grants.read _ _ (stackRead i))
        (by rw [front.memory]; exact fun _ => rfl)
    have localRet := ret.entry_local running (entry_return_local base s)
    refine ⟨⟨out, start.fpcr⟩, _, .small short (localFront.append localRet) rfl,
      ⟨?_, sp, link, running, regs, (localFront.append localRet).entry_platform g.loaded, ?_, ?_, ?_, ?_⟩, rfl⟩
    · rw [status, front.status, hmacSha256_insufficient _ _ _ short]
      rfl
    · intro _ p off
      rw [memory]
      exact front.frame p off
    · intro enough
      exact False.elim (Nat.not_le.mpr short enough)
    · intro enough
      exact False.elim (Nat.not_le.mpr short enough)
    · intro p off _ _
      rw [memory]
      exact front.frame p (fun h => off (inSpill p h))
  · have enough : hmacScratchRequired message ≤ capacity := Nat.le_of_not_gt short
    have room : 96 + message.bytes.size ≤ capacity := enough
    have guardPC : checked.pc = routineAddress base entry + 0x48#64 := by rw [front.pc, if_neg (show ¬ capacity < 96 + message.bytes.size from short)]
    let keyCall := entryKeyCall checked
    obtain ⟨keyPC, keyLink⟩ := entry_key_target base checked guardPC
    have body : entry = entry ∨ entry = key ∨ entry = finish := .inl rfl
    obtain ⟨toKey, _⟩ := run_range_observes body guardPC (by decide)
      (front.execution.keeps_code _ g.loaded) (by decide +kernel)
      (entry_key_call checked) (show keyCall.status = .Running from front.live)
    have beforeKey := front.execution.append toKey
    have keyPtr : keyCall.readReg64 .x0 = s.readReg64 .x0 := by
      simpa (config := {decide := true}) only [keyCall, entryKeyCall, reg_set_pc, reg_write_gpr,
        Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.lr, if_true, if_false] using front.key
    have keyDst : keyCall.readReg64 .x1 = block.base := by
      rw [blockBase, ← front.sp]
      simp (config := {decide := true}) only [keyCall, entryKeyCall, reg_set_pc, reg_write_gpr,
        Arm64.Reg.x1, Arm64.Reg.lr, if_true, if_false]
    have keySp : keyCall.sp = s.sp - 160#64 := front.sp
    have keySrc : keyInput keyCall keyExtent = entryKeyInput s keyExtent := by
      simp only [keyInput, entryKeyInput, keyPtr]
    have keyOut : keyOutput keyCall = block := by
      change (⟨keyCall.readReg64 .x1, 64⟩ : Region) = ⟨block.base, 64⟩
      rw [keyDst]
    have keyStack : profileKeyFrame fast keyCall = keyWork := by
      change stackRegion keyCall.sp (profileKeyFrameBytes fast) = _
      rw [keySp]
      exact profile_entry_nested fast s _ keyFits
    have keyAligned : block.base.toNat % 8 = 0 := by
      rw [blockBase, BitVec.toNat_add]
      change ((s.sp - 160#64).toNat + 96) % (2 ^ 64) % 8 = 0
      omega
    have actualKey : EncodedByteList keyCall.mem (keyCall.readReg64 .x0) keyValue := by
      change EncodedByteList checked.mem (keyCall.readReg64 .x0) keyValue
      rw [keyPtr]
      exact g.keyEncoded.preserved g.keyLayout g.keyFits g.keyValid
        (fun p hit => front.frame p (fun held => g.stackKey p ⟨inSpill p held, hit⟩))
    have keyGrant : ProfileKeyCaller fast os (routineAddress base key) keyCall keyValue keyExtent authority := {
      layout := g.keyLayout
      fits := g.keyFits
      sizeBound := g.keySize
      lengthBound := g.keyLength
      encoded := actualKey
      pc := keyPC
      live := front.live
      available := by rw [keySp]; exact reserve _ keyFits
      aligned := keySp.symm ▸ frameAlign
      inputAligned := by change (keyCall.readReg64 .x0).toNat % 8 = 0; rw [keyPtr]; exact g.keyAligned
      outputAligned := by change (keyCall.readReg64 .x1).toNat % 8 = 0; rw [keyDst]; exact keyAligned
      inputValid := keySrc.symm ▸ g.keyValid
      outputValid := keyOut.symm ▸ blockValid
      shaValid := by rw [entry_profile_key_sha_text]; exact g.shaTextValid
      keyValid := g.keyTextValid
      stackInput := fun p h => g.stackKey p ⟨inKeyStack p (keyStack ▸ h.1), keySrc ▸ h.2⟩
      stackOutput := by
        rw [keyStack, keyOut]
        exact regionSlices_disjoint work _ _ _ _ workValid (by
          have := profile_entry_frame_min fast
          omega) blockFits
      stackSHA := fun p h => g.stackCode p (inKeyStack p (keyStack ▸ h.1))
        (.inr (.inr (.inr (entry_profile_key_sha_text fast os base ▸ h.2))))
      stackKey := fun p h => g.stackCode p (inKeyStack p (keyStack ▸ h.1)) (.inr (.inl h.2))
      outputInput := fun p h => g.stackKey p ⟨inBlock p (keyOut ▸ h.1), keySrc ▸ h.2⟩
      outputSHA := fun p h => g.stackCode p (inBlock p (keyOut ▸ h.1))
        (.inr (.inr (.inr (entry_profile_key_sha_text fast os base ▸ h.2))))
      outputKey := fun p h => g.stackCode p (inBlock p (keyOut ▸ h.1)) (.inr (.inl h.2))
      keyLoaded := beforeKey.keeps_code _ g.keyLoaded
      shaLoaded := by
        rw [entry_profile_shared_sha]
        exact beforeKey.keeps_code (finishSHAProgram fast (profileEntrySHA fast os base)) g.shaLoaded
      inputRead := fun p h => ⟨(g.keyRead p (keySrc ▸ h)).1, beforeKey.grants.read _ _ (g.keyRead p (keySrc ▸ h)).2⟩
      outputWrite := fun p h => ⟨(g.stackWrite p (inBlock p (keyOut ▸ h))).1, by
        rw [beforeKey.grants.write]
        exact (g.stackWrite p (inBlock p (keyOut ▸ h))).2⟩
      stackRead := fun p h => ⟨(g.stackRead p (inKeyStack p (keyStack ▸ h))).1,
        beforeKey.grants.read _ _ (g.stackRead p (inKeyStack p (keyStack ▸ h))).2⟩
      stackWrite := fun p h => ⟨(g.stackWrite p (inKeyStack p (keyStack ▸ h))).1, by
        rw [beforeKey.grants.write]
        exact (g.stackWrite p (inKeyStack p (keyStack ▸ h))).2⟩
      shaRead := fun p h => by
        have original := g.shaRead p (entry_profile_key_sha_text fast os base ▸ h)
        exact ⟨original.1, beforeKey.grants.read _ _ original.2⟩
      shaExecute := fun p h => g.codeExecute p (.inr (.inr (.inr (entry_profile_key_sha_text fast os base ▸ h))))
      keyExecute := fun p h => g.codeExecute p (.inr (.inl h))
    }
    obtain ⟨afterKeyState, keyTrace, _, ⟨afterKeySp, afterKeyPc, afterKeyLive, _, keyFpcr, keyRegs,
        keyX18, keyVectors, keyFPSR, keyTLS, keyBytes, keyFrame⟩, keyPermissions, deriveKey, ownKey⟩ :=
      profile_entry_key_serial fast os (routineAddress base key) ⟨keyCall, start.fpcr⟩
        keyValue keyExtent authority keyGrant
    let afterKey := afterKeyState.cpu
    have throughKey := beforeKey.grants.trans keyPermissions
    have afterKeyMsg : afterKey.readReg64 .x20 = s.readReg64 .x1 := by
      have wanted : afterKey.readReg64 .x20 = keyCall.readReg64 .x20 := keyRegs ⟨3, by decide⟩
      exact wanted.trans ((show keyCall.readReg64 .x20 = checked.readReg64 .x20 from by
        simp (config := {decide := true}) [keyCall, entryKeyCall, Arm64.Reg.x20, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.lr]).trans front.message)
    have afterKeyScratch : afterKey.readReg64 .x21 = s.readReg64 .x2 := by
      have wanted : afterKey.readReg64 .x21 = keyCall.readReg64 .x21 := keyRegs ⟨4, by decide⟩
      exact wanted.trans ((show keyCall.readReg64 .x21 = checked.readReg64 .x21 from by
        simp (config := {decide := true}) [keyCall, entryKeyCall, Arm64.Reg.x21, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.lr]).trans front.scratch)
    have afterKeyMac : afterKey.readReg64 .x22 = s.readReg64 .x3 := by
      have wanted : afterKey.readReg64 .x22 = keyCall.readReg64 .x22 := keyRegs ⟨5, by decide⟩
      exact wanted.trans ((show keyCall.readReg64 .x22 = checked.readReg64 .x22 from by
        simp (config := {decide := true}) [keyCall, entryKeyCall, Arm64.Reg.x22, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.lr]).trans front.mac)
    have afterKeyFrame (p : Addr) (off : ¬ work.Contains p) : afterKey.mem.cells p = s.mem.cells p :=
      (keyFrame p (fun h => off (inKeyStack p (keyStack ▸ h))) (fun h => off (inBlock p (keyOut ▸ h)))).trans
        (front.frame p (fun h => off (inSpill p h)))
    have msgHere : EncodedByteList afterKey.mem (afterKey.readReg64 .x20) message := by
      rw [afterKeyMsg]
      exact g.messageEncoded.preserved g.messageLayout g.messageFits g.messageValid
        (fun p hit => afterKeyFrame p (fun held => g.stackMessage p ⟨held, hit⟩))
    have scratchAt : afterKey.mem.read64 (afterKey.readReg64 .x21) = BitVec.ofNat 64 capacity := by
      rw [afterKeyScratch, ← g.capacityAt]
      apply read64_eq_of_cells
      intro i
      apply afterKeyFrame
      intro held
      have hit := caller_region_contains_offset scratch g.scratchValid i.val (by have := i.isLt; change _ < capacity; omega)
      exact g.stackScratch _ ⟨held, hit⟩
    have blockHere : afterKey.sp + 96#64 = block.base := by rw [afterKeySp, keySp, blockBase]
    have afterKeyCode : (programAt entry (routineAddress base entry)).CodeLoaded afterKey.mem := by
      apply preserve_image g.loaded
      intro i hi
      have hit : (profileEntryText base).Contains (routineAddress base entry + BitVec.ofNat 64 i) := by
        apply caller_region_contains_offset _ g.entryValid
        simpa only [programAt, List.length_map, Array.length_toList] using hi
      exact afterKeyFrame _ (fun hold => g.stackCode _ hold (.inl hit))
    obtain ⟨prepared, prepEvents, prep, prepPC, prepSp, prepLive, prepScratch, prepMac, encoded, prepFrame, ⟨prepTrace⟩⟩ :=
      entry_inner_list base afterKey message k0 capacity messageExtent g.messageLayout g.messageFits msgHere scratchAt
        room g.capacityBound (by rw [afterKeyScratch]; exact g.scratchValid) (by rw [afterKeyMsg]; exact g.messageValid)
        (by rw [blockHere]; exact blockValid) (by rw [afterKeyScratch, afterKeyMsg]; exact g.scratchMessage)
        (by rw [afterKeyScratch, blockHere]; exact fun p h => g.stackScratch p ⟨inBlock p h.2, h.1⟩)
        (by rw [blockHere, ← keyDst]; exact keyBytes)
        (by
          rw [afterKeyScratch]
          apply throughKey.read
          simpa only [BitVec.add_zero] using caller_region_read _ scratch g.scratchValid (fun p h => (g.scratchRead p h).2) 0 8 g.capacityMin)
        (fun p h => by
          rw [throughKey.write]
          exact (g.scratchWrite p (by rwa [afterKeyScratch] at h)).2)
        (fun p h => throughKey.read _ _ (g.messageRead p (by rwa [afterKeyMsg] at h)).2)
        (fun p h => throughKey.read _ _ (g.stackRead p (inBlock p (by rwa [blockHere] at h))).2)
        (afterKeyPc.trans keyLink) (afterKeyCode) afterKeyLive
    have throughPrep := throughKey.trans prep.grants
    let fin := entryFinishCall prepared
    obtain ⟨finishPC, finishLink⟩ := entry_finish_target base prepared prepPC
    obtain ⟨toFin, _⟩ := run_range_observes body prepPC (by decide)
      (prep.keeps_code _ afterKeyCode) (by decide +kernel) (entry_finish_call prepared)
      (show fin.status = .Running from prepLive)
    have beforeFinish := throughPrep.trans toFin.grants
    have finInput : fin.readReg64 .x0 = scratch.base + 8#64 := by
      have h := prepScratch.trans afterKeyScratch
      simp (config := {decide := true}) only [fin, entryFinishCall, Arm64.Reg.x0, Arm64.Reg.x1,
        Arm64.Reg.x2, Arm64.Reg.lr, reg_set_pc, reg_write_gpr, if_true, if_false]
      rw [h]
      rfl
    have finBlock : fin.readReg64 .x1 = block.base := by
      simp (config := {decide := true}) only [fin, entryFinishCall, Arm64.Reg.x1,
        Arm64.Reg.x2, Arm64.Reg.lr, reg_set_pc, reg_write_gpr, if_true, if_false]
      rw [prepSp, blockHere]
    have finMac : fin.readReg64 .x2 = s.readReg64 .x3 := by
      simpa (config := {decide := true}) only [fin, entryFinishCall, Arm64.Reg.x2,
        Arm64.Reg.lr, reg_set_pc, reg_write_gpr, if_true, if_false] using prepMac.trans afterKeyMac
    have finSp : fin.sp = s.sp - 160#64 := prepSp.trans (afterKeySp.trans keySp)

    have finWork : profileFinishWorkspace fast fin = finishWork := by
      change stackRegion fin.sp (finishSHALower fast + 224) = _
      rw [finSp, profile_entry_nested fast s _ (Nat.le_of_eq finishFits)]
      simp only [finishFits, Nat.sub_self]
      rfl
    have finIn : finishInput fin (capacity - 8) = innerRegion := by
      simp only [finishInput, finInput, innerRegion, regionSlice]
    have finKy : finishKey fin = block := by
      change (⟨fin.readReg64 .x1, 64⟩ : Region) = ⟨block.base, 64⟩
      rw [finBlock]
    have finDst : finishMac fin = entryMac s := by simp only [finishMac, finMac, entryMac]
    have changedInScratch (p : Addr) (h : written.Contains p) : scratch.Contains p :=
      regionSlice_inside _ _ _ g.scratchValid (by change _ ≤ capacity; omega) p h
    have prepareKeeps (p : Addr) (out : ¬ written.Contains p) : prepared.mem.cells p = afterKey.mem.cells p := by
      apply prepFrame
      rw [afterKeyScratch]
      exact out
    have finKeyAt (i : Fin 64) : fin.mem.read8 (fin.readReg64 .x1 + BitVec.ofNat 64 i.val) = k0[i.val].toBitVec := by
      rw [finBlock]
      have inRegion := caller_region_contains_offset block blockValid i.val i.isLt
      have same := prepareKeeps (block.base + BitVec.ofNat 64 i.val)
        (fun h => g.stackScratch _ ⟨inBlock _ inRegion, changedInScratch _ h⟩)
      change prepared.mem.read8 _ = _
      rw [read8_of_cell _ same, ← keyDst]
      exact keyBytes i
    have finEncoded : EncodedByteList fin.mem (fin.readReg64 .x0) inner := by
      change EncodedByteList prepared.mem _ inner
      rw [finInput]
      rw [afterKeyScratch] at encoded
      exact encoded
    have innerLayout := hmacInner_layout message k0 capacity enough
    have innerBound : inner.size < 2 ^ 64 := by change capacity - 8 < 2 ^ 64; have := g.capacityBound; omega
    have beforeFinishCode (p : Addr) (hit : profileEntryLinked fast os base p) :
        fin.mem.cells p = s.mem.cells p := by
      change prepared.mem.cells p = s.mem.cells p
      rw [prepareKeeps p (fun h => g.scratchCode p (changedInScratch p h) hit)]
      exact afterKeyFrame p (fun h => g.stackCode p h hit)
    have finishGrant : ProfileFinishCaller fast os (routineAddress base finish) fin inner k0 (capacity - 8) authority := {
      layout := innerLayout
      accessible := Nat.le_refl _
      sizeBound := innerBound
      lengthBound := hmacInner_sha256_length _ _ _ g.messageLength
      typed := finEncoded
      keyAt := finKeyAt
      pc := finishPC
      live := prepLive
      loaded := by
        apply preserve_image g.finishLoaded
        intro i hi
        exact beforeFinishCode _ (.inr (.inr (.inl
          (caller_region_contains_offset _ g.finishTextValid i
            (by simpa only [programAt, List.length_map, Array.length_toList] using hi)))))
      shaLoaded := by
        apply preserve_image g.shaLoaded
        intro i hi
        apply beforeFinishCode
        right; right; right
        cases fast
        · have fit : (finishSHAProgram false (profileEntrySHA false os base)).code.length ≤
              (profileEntrySHAText false os base).bytes :=
            show (finishSHAProgram false 0).code.length ≤ (profileEntrySHAText false .linux 0).bytes by decide +kernel
          exact caller_region_contains_offset _ g.shaTextValid i (hi.trans_le fit)
        · exact caller_region_contains_offset _ g.shaTextValid i hi
      available := by rw [finSp]; exact reserve _ (Nat.le_of_eq finishFits)
      aligned := finSp.symm ▸ frameAlign
      inputAligned := by
        rw [finInput, BitVec.toNat_add]
        change ((s.readReg64 .x2).toNat + 8) % 2 ^ 64 % 8 = 0
        have aligned : (s.readReg64 .x2).toNat % 8 = 0 := g.scratchAligned
        omega
      keyAligned := finBlock.symm ▸ keyAligned
      outputAligned := finMac.symm ▸ g.macAligned
      inputValid := finIn.symm ▸ regionSlice_valid _ _ _ g.scratchValid
        (by change _ ≤ capacity; have := g.capacityMin; omega)
      keyValid := finKy.symm ▸ blockValid
      macValid := finDst.symm ▸ g.macValid
      imageValid := g.shaTextValid
      helperValid := g.finishTextValid
      stackInput := fun p h => g.stackScratch p ⟨inFinishStack p (finWork ▸ h.1), insideInner p (finIn ▸ h.2)⟩
      stackKey := by
        rw [finWork, finKy]
        exact regionSlices_disjoint work _ _ _ _ workValid (by
          have := profile_entry_frame_min fast
          omega) blockFits
      stackMac := fun p h => g.stackMac p ⟨inFinishStack p (finWork ▸ h.1), finDst ▸ h.2⟩
      stackImage := fun p h => g.stackCode p (inFinishStack p (finWork ▸ h.1)) (.inr (.inr (.inr h.2)))
      stackHelper := fun p h => g.stackCode p (inFinishStack p (finWork ▸ h.1)) (.inr (.inr (.inl h.2)))
      macInput := fun p h => g.scratchMac p ⟨insideInner p (finIn ▸ h.2), finDst ▸ h.1⟩
      macKey := fun p h => g.stackMac p ⟨inBlock p (finKy ▸ h.2), finDst ▸ h.1⟩
      macImage := fun p h => g.macCode p (finDst ▸ h.1) (.inr (.inr (.inr h.2)))
      macHelper := fun p h => g.macCode p (finDst ▸ h.1) (.inr (.inr (.inl h.2)))
      inputRead := fun p h => by
        have grant := g.scratchRead p (insideInner p (finIn ▸ h))
        exact ⟨grant.1, beforeFinish.read _ _ grant.2⟩
      keyRead := fun p h => by
        have grant := g.stackRead p (inBlock p (finKy ▸ h))
        exact ⟨grant.1, beforeFinish.read _ _ grant.2⟩
      macWrite := fun p h => by
        have grant := g.macWrite p (finDst ▸ h)
        exact ⟨grant.1, by rw [beforeFinish.write]; exact grant.2⟩
      stackRead := fun p h => by
        have grant := g.stackRead p (inFinishStack p (finWork ▸ h))
        exact ⟨grant.1, beforeFinish.read _ _ grant.2⟩
      stackWrite := fun p h => by
        have grant := g.stackWrite p (inFinishStack p (finWork ▸ h))
        exact ⟨grant.1, by rw [beforeFinish.write]; exact grant.2⟩
      shaRead := fun p h => by
        have grant := g.shaRead p h
        exact ⟨grant.1, beforeFinish.read _ _ grant.2⟩
      helperExecute := fun p h => g.codeExecute p (.inr (.inr (.inl h)))
      shaExecute := fun p h => g.codeExecute p (.inr (.inr (.inr h)))
    }
    let finishStart : State := ⟨fin, afterKeyState.fpcr⟩
    obtain ⟨afterFinState, _, finishBody, _, ranFinish, finishResult, finishFrame, _, _, _⟩ :=
      profile_finish_serial fast os (routineAddress base finish) finishStart inner k0 (capacity - 8) authority finishGrant
    let afterFin := afterFinState.cpu
    have afterFinSp := finishResult.stack
    have afterFinPc := finishResult.pc
    have afterFinLive := finishResult.live
    have digest := finishResult.digest
    have afterFinLoaded : (programAt entry (routineAddress base entry)).CodeLoaded afterFin.mem := by
      apply preserve_image g.loaded
      intro i hi
      let addr := routineAddress base entry + BitVec.ofNat 64 i
      have own : (profileEntryText base).Contains addr := caller_region_contains_offset _ g.entryValid i
        (by simpa only [programAt, List.length_map, Array.length_toList] using hi)
      change afterFinState.cpu.mem.cells addr = s.mem.cells addr
      exact (finishFrame addr (fun hit => g.stackCode _ (inFinishStack _ (finWork ▸ hit)) (.inl own))
        (fun hit => g.macCode _ (finDst ▸ hit) (.inl own))).trans (beforeFinishCode addr (.inl own))
    let done := (afterFin.writeReg64 .x0 0#64).setPC (afterFin.pc + 4#64)
    obtain ⟨success, _⟩ := run_range_observes body (afterFinPc.trans finishLink) (by decide)
      afterFinLoaded (by decide +kernel) (entry_set_success afterFin)
      (show done.status = .Running from afterFinLive)

    have doneSp : done.sp = s.sp - 160#64 := afterFinSp.trans finSp
    have donePC : done.pc = routineAddress base entry + 0x114#64 := by
      change afterFin.pc + 4#64 = _
      rw [afterFinPc, finishLink, BitVec.add_assoc]
      rfl
    have doneSpAligned : done.spAligned = true := by simp [Arm64.State.spAligned, doneSp, mask]
    have keptSpill (i : Fin 96) : done.mem.cells (done.sp + BitVec.ofNat 64 i.val) =
        (frameMem s 160#64).cells (done.sp + BitVec.ofNat 64 i.val) := by
      let p := done.sp + BitVec.ofNat 64 i.val
      have hit : spills.Contains p := by
        have addr : p = spills.base + BitVec.ofNat 64 i.val := by rw [show spills.base = s.sp - 160#64 from rfl, ← doneSp]
        rw [addr]
        exact caller_region_contains_offset spills spillsValid i.val i.isLt
      have apart : ¬ written.Contains p := fun h => g.stackScratch p ⟨inSpill p hit, changedInScratch p h⟩
      have offMac : ¬ (entryMac s).Contains p := fun h => g.stackMac p ⟨inSpill p hit, h⟩
      have offFin : ¬ finishWork.Contains p := by
        rw [spillsEq] at hit
        exact fun h => regionSlices_disjoint work _ _ _ _ workValid (by omega) spillsFit p ⟨h, hit⟩
      have offKey : ¬ keyWork.Contains p := by
        rw [spillsEq] at hit
        exact fun h => regionSlices_disjoint work _ _ _ _ workValid (by omega) spillsFit p ⟨h, hit⟩
      have offBlock : ¬ block.Contains p := by
        rw [spillsEq] at hit
        exact fun h => regionSlices_disjoint work _ _ _ _ workValid (by have := profile_entry_frame_min fast; omega) blockFits p ⟨hit, h⟩
      change afterFin.mem.cells p = _
      rw [finishFrame p (by rwa [finWork]) (by rwa [finDst]), show fin.mem = prepared.mem from rfl,
        prepareKeeps p apart, keyFrame p (by rwa [keyStack]) (by rwa [keyOut]),
        show keyCall.mem = checked.mem from rfl, front.memory]
    have readSpill (i : Fin 12) : done.mem.canRead (done.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      have initial := front.execution.grants.read _ _ (stackRead i)
      rw [front.memory] at initial
      rw [doneSp]
      rw [doneSp] at keptSpill
      exact (canRead_cells_eq _ _ _ 8 (fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact keptSpill ⟨8 * i.val + j, by have := i.isLt; omega⟩)).trans initial
    obtain ⟨out, ret, status, sp, link, running, registers, memory⟩ :=
      entry_return base s done (success.keeps_code _ afterFinLoaded) donePC afterFinLive doneSp doneSpAligned
        readSpill keptSpill
    have toKeyTrace := entry_key_call_events base checked guardPC
    rw [front.sp] at toKeyTrace
    rw [toKeyTrace] at toKey
    have toFinishTrace := entry_finish_call_events base prepared prepPC
    have preparedSP : prepared.sp = s.sp - 160#64 := finSp
    rw [preparedSP] at toFinishTrace
    rw [toFinishTrace] at toFin
    have successTrace := entry_success_events base afterFin (afterFinPc.trans finishLink)
    rw [afterFinSp, finSp] at successTrace
    rw [successTrace] at success
    have localKey := toKey.entry_local front.live (entry_key_call_local base _)
    have localPrep := prep.entry_local prepLive
      (prepTrace.entry_local (afterKeyPc.trans keyLink) afterKeyCode)
    have localFinish := toFin.entry_local prepLive (entry_finish_call_local base _)
    have localSuccess := success.entry_local afterFinLive (entry_success_local base _)
    have localRet := ret.entry_local running (entry_return_local base s)
    have firstPlatform := (localFront.append localKey).entry_platform g.loaded
    have keyPlatform : FinishPlatform keyCall afterKey := ⟨keyX18, keyVectors, keyFPSR, keyTLS⟩
    have middlePlatform := (localPrep.append localFinish).entry_platform afterKeyCode
    have exitPlatform := (localSuccess.append localRet).entry_platform afterFinLoaded
    have platform := exitPlatform.trans (finishResult.platform.trans
      (middlePlatform.trans (keyPlatform.trans firstPlatform)))
    let scope := profileEntryScope fast os base s keyExtent messageExtent capacity
    have keyWrites (p : Addr) (h : (profileKeyScope fast os (routineAddress base key) keyCall keyExtent).exclusive p) :
        scope.exclusive p := by
      rcases h with output | frame
      · exact .inl (inBlock p (keyOut ▸ output))
      · exact .inl (inKeyStack p (keyStack ▸ frame))
    have keyReads (p : Addr) (h : (profileKeyScope fast os (routineAddress base key) keyCall keyExtent).protected p) :
        scope.protected p := by
      rcases h with (source | code | sha) | write
      · exact .inl (.inr (.inl (keySrc ▸ source)))
      · exact .inl (.inl (.inr (.inl code)))
      · exact .inl (.inl (.inr (.inr (.inr (entry_profile_key_sha_text fast os base ▸ sha)))))
      · exact .inr (keyWrites p write)
    have finCoverage : NestedScope (profileFinishScope fast os (routineAddress base finish) fin (capacity - 8)) scope := by
      have writes (p : Addr) (h : (profileFinishScope fast os (routineAddress base finish) fin (capacity - 8)).exclusive p) :
          scope.exclusive p := by
        rcases h with stack | mac
        · exact .inl (inFinishStack p (finWork ▸ stack))
        · exact .inr (.inr (finDst ▸ mac))
      refine ⟨?_, writes⟩
      intro p h
      rcases h with (input | normalized | code | sha) | write
      · exact .inr (.inr (.inl (insideInner p (finIn ▸ input))))
      · exact .inr (.inl (inBlock p (finKy ▸ normalized)))
      · exact .inl (.inl (.inr (.inr (.inl code))))
      · exact .inl (.inl (.inr (.inr (.inr sha))))
      · exact .inr (writes p write)
    refine ⟨⟨out, afterFinState.fpcr⟩, _,
      .full (keyStart := ⟨keyCall, start.fpcr⟩) (keyOut := afterKeyState) (finishStart := finishStart)
        (finishOut := afterFinState) enough (localFront.append localKey) rfl
        ⟨keySp, keyPtr, keyDst.trans blockBase, keyLink⟩ front.live deriveKey
        (fun e h => lift_sha_access (ownKey e h) keyReads keyWrites)
        (fun p off => keyFrame p (fun h => off (keyWrites p (.inr h))) (fun h => off (keyWrites p (.inl h))))
        afterKeyLive ⟨afterKeyPc.trans keyLink, afterKeySp.trans keySp, afterKeyMsg, afterKeyScratch⟩
        prepTrace (localPrep.append localFinish) rfl
        ⟨finishPC, finSp, finInput, finBlock.trans blockBase, finMac, finishLink⟩
        finishGrant finishBody finCoverage ranFinish
        (fun p off => finishFrame p (fun h => off (finCoverage.writable p (.inl h))) (fun h => off (finCoverage.writable p (.inr h))))
        afterFinLive (localSuccess.append localRet) rfl,
      ⟨?_, sp, link, running, registers, platform, ?_, ?_, ?_, ?_⟩, finishResult.fpcr.trans keyFpcr⟩
    · rw [hmacSha256_success _ _ _ enough g.messageLength, status]
      simp [done, Arm64.Reg.x0, HmacResult.status]
    · intro small
      exact False.elim (short small)
    · intro _
      rw [memory, show done.mem = afterFin.mem from rfl, ← finMac, digest,
        hmacFinish_hmacInner]
    · intro _
      rw [memory, show done.mem = afterFin.mem from rfl]
      rw [← (show fin.readReg64 .x0 = s.readReg64 .x2 + 8#64 from finInput)]
      apply finEncoded.preserved innerLayout (show inner.size ≤ capacity - 8 from Nat.le_refl _)
        finishGrant.inputValid
      intro p h
      exact finishFrame p (fun hit => finishGrant.stackInput p ⟨hit, h⟩)
        (fun hit => finishGrant.macInput p ⟨hit, h⟩)
    · intro p offStack offScratch offMac
      rw [memory, show done.mem = afterFin.mem from rfl,
        finishFrame p (fun h => offStack (inFinishStack p (finWork ▸ h))) (by rwa [finDst]),
        show fin.mem = prepared.mem from rfl, prepareKeeps p offScratch]
      exact afterKeyFrame p offStack


end Crypto.HMACSHA256.ARM64
