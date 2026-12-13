import Proofs.HMACSHA256.X86EntryCalleeSchedule
import Proofs.HMACSHA256.X86EntryExecution
import Proofs.HMACSHA256.X86EntryProfileGrants
import Proofs.HMACSHA256.X86FinishSchedule

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset memoryBytes32)
open Crypto.Baseline (Authority Region BorrowScope)
open KeyProfile (System)

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

structure ProfileEntryResult (fast : Bool) (s out : Cpu) (input message : ByteList) (capacity : Nat) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (hmacSha256 input message capacity).status
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  failure : capacity < hmacScratchRequired message →
    ∀ p, ¬ (entrySaved s).Contains p → out.mem.read p = s.mem.read p
  digest : hmacScratchRequired message ≤ capacity →
    memoryBytes32 (byteView out.mem) (s.regs.get .rcx) =
      (EthLib.Cryptography.Hash.Hmac.hmac32 input.bytes message.bytes).map UInt8.toBitVec
  inner : hmacScratchRequired message ≤ capacity →
    EncodedByteList (byteView out.mem) (s.regs.get .rdx + 8#64) (hmacInner message (hmacKey input) capacity)
  frame : ∀ p, ¬ (profileEntryWorkspace fast s).Contains p →
    ¬ (⟨s.regs.get .rdx + 8#64, 88 + message.bytes.size⟩ : Region).Contains p →
    ¬ (entryMac s).Contains p → out.mem.read p = s.mem.read p

structure EntryKeyArguments (s called : Cpu) : Prop where
  stack : called.regs.get .rsp = s.regs.get .rsp - 128#64
  source : called.regs.get .rdi = s.regs.get .rdi
  dest : called.regs.get .rsi = s.regs.get .rsp - 120#64

structure EntryFinishArguments (s called : Cpu) : Prop where
  stack : called.regs.get .rsp = s.regs.get .rsp - 128#64
  source : called.regs.get .rdi = s.regs.get .rdx + 8#64
  keyBlock : called.regs.get .rsi = s.regs.get .rsp - 120#64
  dest : called.regs.get .rdx = s.regs.get .rcx

inductive ProfileEntrySerial (fast : Bool) (os : System) (base : Val) (authority : Authority)
    (s : Cpu) (input message : ByteList) (keyExtent capacity : Nat) (scope : BorrowScope) : Cpu → Prop where
  | short {checked out : Cpu}
      (small : capacity < hmacScratchRequired message)
      (guard : EntryPrefix base s checked capacity message.bytes.size)
      (tail : runRange entry 0x100 8 checked = some out)
      (executed : LinkedExecution base authority s (entryFrontEvents base s capacity ++
        frameReturnEvents .entry (routineAddress base entry + 0x100#64) (s.regs.get .rsp - 120#64)) out) :
        ProfileEntrySerial fast os base authority s input message keyExtent capacity scope out
  | full {checked called postKey header padded copier prepared invoke afterFinish out : Cpu} {keyTrace : List Event}
      (room : hmacScratchRequired message ≤ capacity)
      (guard : EntryPrefix base s checked capacity message.bytes.size)
      (keyCall : runRange entry 0x3a 3 checked = some called)
      (keyRan : EntryKeyPath fast os (routineAddress base key) called input keyExtent authority keyTrace postKey)
      (keyArguments : EntryKeyArguments s called)
      (keyScope : NestedScope (profileKeyScope fast os (routineAddress base key) called keyExtent) scope)
      (head : runRange entry 0x45 8 postKey = some header)
      (pad : runRange entry 0x72 24 header = some padded)
      (copySetup : runRange entry 0xd9 4 padded = some copier)
      (copy : loadedSteps entry (routineAddress base entry) copier (message.bytes.size + 1) = some prepared)
      (finishCall : runRange entry 0xeb 4 prepared = some invoke)
      (finishRan : ProfileFinishSerial fast os (routineAddress base finish) invoke afterFinish
        (hmacInner message (hmacKey input) capacity) (hmacKey input) (capacity - 8) authority)
      (finishCaller : ProfileFinishCaller fast os (routineAddress base finish) invoke
        (hmacInner message (hmacKey input) capacity) (hmacKey input) (capacity - 8) authority)
      (finishArguments : EntryFinishArguments s invoke)
      (finishScope : NestedScope (profileFinishScope fast os (routineAddress base finish) invoke (capacity - 8)) scope)
      (status : runRange entry 0xfb 1 afterFinish = some (successState afterFinish))
      (tail : runRange entry 0x100 8 (successState afterFinish) = some out)
      (frontSteps : LinkedExecution base authority s (entryFrontEvents base s capacity ++
        entryKeySetupEvents base (s.regs.get .rsp - 120#64)) called)
      (innerSteps : LinkedExecution base authority postKey
        ((((entryHeaderEvents base (s.regs.get .rdx) (s.regs.get .rsi) ++
        x86PadEvents false (routineAddress base entry + 0x72#64) (s.regs.get .rsp - 120#64) (s.regs.get .rdx) 8) ++
        entryCopySetupEvents base (s.regs.get .rsi)) ++
        copyEvents (routineAddress base entry + 0xe9#64) (s.regs.get .rsi + BitVec.ofNat 64 message.offset)
          (s.regs.get .rdx + 96#64) message.bytes.size) ++
        entryFinishSetupEvents base (s.regs.get .rsp - 120#64)) invoke)
      (returnSteps : LinkedExecution base authority afterFinish (entryStatusEvents base ++
        frameReturnEvents .entry (routineAddress base entry + 0x100#64) (s.regs.get .rsp - 120#64)) out) :
        ProfileEntrySerial fast os base authority s input message keyExtent capacity scope out

theorem profile_entry_serial (fast : Bool) (os : System) (base : Val) (s : Cpu)
    (input message : ByteList) (keyExtent messageExtent capacity : Nat) (authority : Authority)
    (g : ProfileEntryCaller fast os base s input message keyExtent messageExtent capacity authority)
    (noCodeWrite : ∀ p, ProfileEntryImages fast os base p → ¬ authority.writable p) :
    ∃ out, ProfileEntrySerial fast os base authority s input message keyExtent capacity
        (profileEntryScope fast os base s keyExtent messageExtent capacity) out ∧
      ProfileEntryResult fast s out input message capacity := by
  have keyLayout := g.keyLayout
  have messageLayout := g.messageLayout
  have keyFits := g.keyFits
  have messageFits := g.messageFits
  have minCap := g.capacityMin
  have cap64 := g.capacitySize
  have size := g.capacityAt
  have encodedMessage := g.encodedMessage
  have pc := g.pc
  have live := g.live
  have df := g.direction
  have entryCanon (off : Nat) (hi : off < entry.image.size) :
      canonical (routineAddress base entry + BitVec.ofNat 64 off) = true :=
    g.codeCanonical _ (.inl (caller_region_contains_offset (entryImage base) g.entryTextValid off hi))
  let sp := s.regs.get .rsp
  let n := profileEntryFrameBytes fast
  let fn := finishSHAFrameBytes fast + 192
  let kn := profileKeyFrameBytes fast
  let work := profileEntryWorkspace fast s
  let saved := entrySaved s
  let push := entryHelperReturn s
  let block := entryKeyBlock s
  let changed := regionSlice (entryScratch s capacity) 8 (88 + message.bytes.size)
  let k0 := hmacKey input
  have within : n ≤ sp.toNat := g.available
  have low : 128 ≤ n := profile_entry_frame_min fast
  have keyFit : kn + 128 ≤ n := profile_entry_key_fits fast
  have finishFit : n = fn + 128 := by unfold n fn profileEntryFrameBytes; omega
  have stackValid : work.Valid := stackRegion_valid sp n within
  have belowReturn := frame_base_end sp n within
  have scopeBytes : work.bytes = n := rfl
  have valid (off bytes : Nat) (fits : off + bytes ≤ n) : (regionSlice work off bytes).Valid :=
    regionSlice_valid _ _ _ stackValid (by rw [scopeBytes]; exact fits)
  have inside (off bytes : Nat) (fits : off + bytes ≤ n) (p : Val)
      (hit : (regionSlice work off bytes).Contains p) : work.Contains p :=
    regionSlice_inside _ _ _ stackValid (by rw [scopeBytes]; exact fits) p hit
  have inScratch (p : Val) (room : 96 + message.bytes.size ≤ capacity) (h : changed.Contains p) :
      (entryScratch s capacity).Contains p :=
    regionSlice_inside _ _ _ g.scratchValid (by change 8 + (88 + _) ≤ capacity; omega) p h
  have savedRegion : saved = regionSlice work (n - 48) 48 := (profile_entry_saved_slice fast s).symm
  have pushRegion : push = regionSlice work (n - 128) 8 := (profile_entry_helper_return_slice fast s).symm
  have blockRegion : block = regionSlice work (n - 120) 64 := (profile_entry_key_block_slice fast s).symm
  have savedValid : saved.Valid := by rw [savedRegion]; exact valid _ _ (by omega)
  have pushValid : push.Valid := by rw [pushRegion]; exact valid _ _ (by omega)
  have savedInside (p : Val) (hit : saved.Contains p) : work.Contains p :=
    inside _ _ (by omega) p (savedRegion ▸ hit)
  have pushInside (p : Val) (hit : push.Contains p) : work.Contains p :=
    inside _ _ (by omega) p (pushRegion ▸ hit)
  have blockValid : block.Valid := by rw [blockRegion]; exact valid _ _ (by omega)
  have blockInside (p : Val) (hit : block.Contains p) : work.Contains p :=
    inside _ _ (by omega) p (blockRegion ▸ hit)
  have metadata : 24 ≤ messageExtent := by
    have a := messageLayout.1
    have b := messageLayout.2.2.1
    omega
  have scratchOff (i : Nat) (hi : i < 8) :
      48 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - savedBase s).toNat := by
    have hit := caller_region_contains_offset (entryScratch s capacity) g.scratchValid i (by change i < capacity; omega)
    exact caller_outside_delta saved savedValid _
      (fun h => g.stackScratch _ ⟨savedInside _ h,hit⟩)
  have msgOff (i : Nat) (hi : i < 8) :
      48 ≤ (s.regs.get .rsi + 16#64 + BitVec.ofNat 64 i - savedBase s).toNat := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ g.messageValid (16 + i) (by change 16 + i < messageExtent; omega)
    exact caller_outside_delta saved savedValid _
      (fun h => g.stackMessage _ ⟨savedInside _ h,hit⟩)
  have msgLen := (byteView_read64 s.mem _).trans encodedMessage.count
  obtain ⟨checked, ⟨front⟩⟩ := entry_prefix base s capacity message.bytes.size cap64 (by have := g.messageLength; omega)
    size msgLen scratchOff msgOff pc live (entryCanon 0x100 (by decide +kernel))
  have frontFrame (p : Val) (off : ¬ saved.Contains p) : checked.mem.read p = s.mem.read p := by
    rw [front.memory]
    exact frame_saved_outside _ _ _ (caller_outside_delta saved savedValid p off)
  have frontStack (p : Val) (off : ¬ work.Contains p) : checked.mem.read p = s.mem.read p :=
    frontFrame p (fun h => off (savedInside p h))
  have outsideRet (i : Nat) (hi : i < 8) : ¬ work.Contains (sp + BitVec.ofNat 64 i) := by
    have hit := caller_region_contains_offset (entryReturn s) g.returnValid i hi
    intro h
    change (sp - BitVec.ofNat 64 n).toNat ≤ _ ∧ (sp + BitVec.ofNat 64 i).toNat < (sp - BitVec.ofNat 64 n).toNat + n at h
    change sp.toNat ≤ (sp + BitVec.ofNat 64 i).toNat ∧ _ at hit
    change (sp - BitVec.ofNat 64 n).toNat + n = sp.toNat at belowReturn
    omega
  have blockBase : block.base = sp - 120#64 := congrArg Region.base (entry_slice s 704 64 (by decide))
  have pushBase : push.base = sp - 128#64 := congrArg Region.base (entry_slice s 696 8 (by decide))
  have scratchRead : ReadWord authority (s.regs.get .rdx) := by
    intro i hi
    have hit := caller_region_contains_offset (entryScratch s capacity) g.scratchValid i (by
      change i < capacity
      omega)
    exact ⟨g.scratchCanonical _ hit, g.scratchRead _ hit⟩
  have msgRead (off : Nat) (fit : off + 8 ≤ messageExtent) :
      ReadWord authority (s.regs.get .rsi + BitVec.ofNat 64 off) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (entryMessage s messageExtent) g.messageValid (off + i) (by
      change off + i < messageExtent
      omega)
    exact ⟨g.messageCanonical _ hit, g.messageRead _ hit⟩
  have entryText (i : Nat) (hi : i < entry.image.size) :
      ¬ authority.writable (routineAddress base entry + BitVec.ofNat 64 i) := by
    intro h
    exact noCodeWrite _ (.inl (caller_region_contains_offset _ g.entryTextValid i hi)) h
  have entryExec : EntryCodeRights base authority := by
    intro i hi
    exact ⟨entryCanon i hi, g.execute _ (.inl (caller_region_contains_offset _ g.entryTextValid i hi))⟩
  have fetchedFront :
      LinkedExecution base authority s (entryFrontEvents base s capacity) checked := by
    let start := enteredFrame .entry s
    have startLive := (entered_frame_live .entry s).trans live
    have startDF := (entered_frame_direction .entry s).trans df
    have startPC : start.rip = routineAddress base entry + 0xe#64 := by rw [entered_frame_pc, pc]; rfl
    have saveWrite (i : Nat) (hi : i < 48) :
        canonical (savedBase s + BitVec.ofNat 64 i) = true ∧
        authority.writable (savedBase s + BitVec.ofNat 64 i) := by
      have hit := savedInside _ (caller_region_contains_offset saved savedValid i hi)
      exact ⟨g.stackCanonical _ hit, g.stackWrite _ hit⟩
    have pro := run_range_observes (.inl rfl) g.entryLoaded entryText (prologue_decoded .entry)
      front.enter (frame_prologue_ready .entry base authority s pc live df entryExec saveWrite)
    have setupReady := entry_capacity_ready start startPC startLive startDF entryExec
      (by rw [entered_frame_register .entry s .rdx (by decide)]; exact scratchRead)
      (by rw [entered_frame_register .entry s .rsi (by decide)]; exact msgRead 16 (by omega))
    have setup := run_range_observes (.inl rfl) (pro.keeps_routine entry g.entryLoaded entryText)
      entryText entry_capacity_decoded front.arguments
      (by simpa only [entry_capacity_decoded, Option.getD_some] using setupReady)
    have setupEq := Option.some.inj (front.arguments.symm.trans (entry_capacity_setup start startLive))
    have setupPC : front.setup.rip = routineAddress base entry + 0x27#64 := by
      rw [setupEq]
      change start.rip + 25#64 = _
      rw [startPC, BitVec.add_assoc]
      rfl
    have setupLive : front.setup.ms = none := by rw [setupEq]; exact startLive
    have setupDF : front.setup.flags.df = false := by rw [setupEq]; exact startDF
    have entered := pro.append setup
    have guarded := runGuard_observes front.guard setupPC setupLive setupDF entryExec
      (entered.keeps_routine entry g.entryLoaded entryText) entryText
    have headEvents : rangeEvents (saveCode .entry) s =
        frameEnterEvents .entry (routineAddress base entry) (s.regs.get .rsp) := by
      rw [frame_prologue_events _ _ live, pc]
    have arguments := entry_capacity_events start startPC startLive
    rw [entered_frame_register .entry s .rdx (by decide), entered_frame_register .entry s .rsi (by decide)] at arguments
    simp only [entry_capacity_decoded, Option.getD_some, start] at arguments
    have setupCap : (front.setup.regs.get .rcx).toNat = capacity := by
      rw [setupEq, (capacity_state_registers start).1, entered_frame_register .entry s .rdx (by decide)]
      have kept : start.mem.readSize .q (s.regs.get .rdx) = s.mem.readSize .q (s.regs.get .rdx) := by
        apply Mem.readN_congr
        intro j hj
        exact frame_saved_outside .entry s _ (scratchOff j hj)
      rw [kept, size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cap64]
    rw [headEvents] at pro
    rw [arguments] at setup
    rw [setupPC, setupCap] at guarded
    exact (pro.append setup).append guarded
  have fetchedReturn (before out : Cpu)
      (spAt : before.regs.get .rsp = sp - 120#64)
      (pcAt : before.rip = routineAddress base entry + 0x100#64)
      (running : before.ms = none) (forward : before.flags.df = false)
      (loaded : entry.Loaded (routineAddress base entry) before.mem.read)
      (leave : runRange entry 0x100 8 before = some out) :
      LinkedExecution base authority before
        (frameReturnEvents .entry (routineAddress base entry + 0x100#64) (s.regs.get .rsp - 120#64)) out := by
    have saveStart : before.regs.get .rsp + 72#64 = savedBase s := by
      rw [spAt, savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    have readAll (j : Nat) (hj : j < 56) :
        canonical (before.regs.get .rsp + 72#64 + BitVec.ofNat 64 j) = true ∧
        authority.readable (before.regs.get .rsp + 72#64 + BitVec.ofNat 64 j) := by
      rw [saveStart]
      by_cases inSaves : j < 48
      · have hit := savedInside _ (caller_region_contains_offset saved savedValid j inSaves)
        exact ⟨g.stackCanonical _ hit, g.stackRead _ hit⟩
      · have back : savedBase s + BitVec.ofNat 64 j = sp + BitVec.ofNat 64 (j - 48) := by
          have sum : j = 48 + (j - 48) := by omega
          nth_rw 1 [sum]
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
          exact congrArg (· + BitVec.ofNat 64 (j - 48)) (BitVec.sub_add_cancel _ _)
        rw [back]
        have hit := caller_region_contains_offset (entryReturn s) g.returnValid (j - 48) (by change j - 48 < 8; omega)
        exact ⟨(g.returnRead _ hit).2, (g.returnRead _ hit).1⟩
    have executed := run_range_observes (.inl rfl) loaded entryText entry_return_decoded leave
      (frame_epilogue_ready .entry base authority before pcAt running forward entryExec readAll)
    have observed := frame_return_events .entry before running
    rw [pcAt, spAt] at observed
    simp only [HmacRoutine.locals, HmacRoutine.allocLength, sp] at observed
    rw [observed] at executed
    exact executed
  by_cases short : capacity < hmacScratchRequired message
  · have retWord : checked.mem.readSize .q sp = s.mem.readSize .q sp := by
      apply Mem.readN_congr
      intro i hi
      exact frontStack _ (outsideRet i hi)
    have savedWords (i : Fin 6) : checked.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
        s.regs.get (savedReg i) := by rw [front.memory]; exact frame_saved_word _ _ i
    obtain ⟨out, leave, stack, link, status, running, _, registers, memory⟩ :=
      entry_return_frame s checked front.live front.sp g.returnCanonical retWord savedWords

    have endPC : checked.rip = routineAddress base entry + 0x100#64 := by
      rw [front.pc, if_pos (show capacity < 96 + message.bytes.size from short)]
    have returned := fetchedReturn checked out front.sp endPC front.live (front.df.trans df)
      (fetchedFront.keeps_routine entry g.entryLoaded entryText) leave
    refine ⟨out, .short short front leave (fetchedFront.append returned), ?_⟩
    · refine ⟨?_, running, stack, link, registers, ?_, ?_, ?_, ?_⟩
      · rw [status, front.status, hmacSha256_insufficient _ _ _ short]
        rfl
      · intro _ p h
        rw [memory]
        exact frontFrame p h
      · exact fun h => False.elim (Nat.not_le.mpr short h)
      · exact fun h => False.elim (Nat.not_le.mpr short h)
      · intro p h _ _
        rw [memory]
        exact frontStack p h
  have enough : hmacScratchRequired message ≤ capacity := Nat.le_of_not_gt short
  have room : 96 + message.bytes.size ≤ capacity := enough
  have keyPC : checked.rip = routineAddress base entry + 0x3a#64 := by
    rw [front.pc, if_neg (show ¬ capacity < 96 + message.bytes.size from short)]
  let keyCall := entryKeyCall checked
  obtain ⟨rdi, rsi, rsp, mem⟩ := entry_key_arguments checked
  have keyIn : keyCall.regs.get .rdi = s.regs.get .rdi := rdi.trans front.key
  have keyOut : keyCall.regs.get .rsi = block.base := rsi.trans (front.sp.trans blockBase.symm)
  have keySP : keyCall.regs.get .rsp = sp - 128#64 := by
    rw [rsp, front.sp, BitVec.sub_sub]
    rfl
  have keyTarget := entry_key_target base checked keyPC
  have keyRegister : checked.regs.get .rsp - 8#64 = push.base := rsp.symm.trans (keySP.trans pushBase.symm)
  have target : canonical (checked.rip + 710#64) = true := by
    change canonical keyCall.rip = true
    rw [keyTarget]
    apply g.codeCanonical _ ∘ Or.inr ∘ Or.inl
    have hit := caller_region_contains_offset _ g.keyTextValid 0 (by
      change 0 < (KeyProfile.x86Key os fast).image.size
      cases os <;> cases fast <;> decide +kernel)
    simpa only [profileEntryKeyText, profileKeyText, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit
  have enterKey := entry_key_call checked front.live target
  have keyLink : keyCall.mem.readSize .q (keyCall.regs.get .rsp) = routineAddress base entry + 0x45#64 := by
    rw [mem, rsp, read64_write64, keyPC, BitVec.add_assoc]
    rfl
  have pushOutside (p : Val) (off : ¬ push.Contains p) : keyCall.mem.read p = checked.mem.read p := by
    rw [mem, keyRegister]
    exact store64_outside _ _ _ _ (caller_outside_delta _ pushValid p off)
  have keyCallFrame (p : Val) (off : ¬ work.Contains p) : keyCall.mem.read p = s.mem.read p :=
    (pushOutside p (fun h => off (pushInside p h))).trans (frontStack p off)
  have keyGrants := profile_entry_key_grants g keyTarget front.live (front.df.trans df) keyIn keyOut keySP keyLink keyCallFrame
  obtain ⟨afterKey, keyTrace, _, keyRun, keyRes⟩ := entry_key_serial keyGrants
  obtain ⟨keySp, keyPc, keyLive, keyDf, _, keySaved, keyBytes, keyFrame⟩ := keyRes
  have afterKeySP : afterKey.regs.get .rsp = block.base := by
    rw [keySp, keySP, blockBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have afterKeyLive := keyLive
  have afterKeyDF : afterKey.flags.df = false := keyDf.trans (front.df.trans df)
  have afterKeyPc : afterKey.rip = routineAddress base entry + 0x45#64 := keyPc.trans keyLink
  have messagePtr : afterKey.regs.get .rbp = s.regs.get .rsi := by
    have value : afterKey.regs.get .rbp = keyCall.regs.get .rbp := keySaved ⟨1, by decide⟩
    have same : keyCall.regs.get .rbp = checked.regs.get .rbp := by
      simp (config := {decide := true}) [keyCall, entryKeyCall, Cpu.push, Cpu.setRip, Cpu.setReg,
        Cpu.writeMem, Regs.get_set_ne]
    exact value.trans (same.trans front.message)
  have scratchPtr : afterKey.regs.get .r12 = s.regs.get .rdx := by
    have value : afterKey.regs.get .r12 = keyCall.regs.get .r12 := keySaved ⟨2, by decide⟩
    have same : keyCall.regs.get .r12 = checked.regs.get .r12 := by
      simp (config := {decide := true}) [keyCall, entryKeyCall, Cpu.push, Cpu.setRip, Cpu.setReg,
        Cpu.writeMem, Regs.get_set_ne]
    exact value.trans (same.trans front.scratch)
  have macPtr : afterKey.regs.get .r13 = s.regs.get .rcx := by
    have value : afterKey.regs.get .r13 = keyCall.regs.get .r13 := keySaved ⟨3, by decide⟩
    have same : keyCall.regs.get .r13 = checked.regs.get .r13 := by
      simp (config := {decide := true}) [keyCall, entryKeyCall, Cpu.push, Cpu.setRip, Cpu.setReg,
        Cpu.writeMem, Regs.get_set_ne]
    exact value.trans (same.trans front.mac)

  have keyWork := (profile_entry_key_frame_slice fast s keyCall keySP).symm
  have keyArea : keyOutput keyCall = block := by
    change (⟨keyCall.regs.get .rsi, 64⟩ : Region) = ⟨block.base, 64⟩
    rw [keyOut]
  have afterKeyFrame (p : Val) (off : ¬ work.Contains p) : afterKey.mem.read p = s.mem.read p := by
    rw [keyFrame p (fun h => off (inside (n - (kn + 128)) kn (by omega) p (by rwa [keyWork] at h)))
      (fun h => off (blockInside p (keyArea ▸ h)))]
    exact keyCallFrame p off
  have msg : EncodedByteList (byteView afterKey.mem) (afterKey.regs.get .rbp) message := by
    rw [messagePtr]
    apply encodedMessage.preserved messageLayout messageFits g.messageValid
    intro p h
    exact congrArg (fun b => some (none, b)) (afterKeyFrame p (fun hit => g.stackMessage p ⟨hit,h⟩))
  have cap : afterKey.mem.readSize .q (afterKey.regs.get .r12) = BitVec.ofNat 64 capacity := by
    rw [scratchPtr, ← size]
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    exact afterKeyFrame _ (fun h => g.stackScratch _ ⟨h,
      caller_region_contains_offset _ g.scratchValid i (by change i < capacity; omega)⟩)
  have entryCode : entry.Loaded (routineAddress base entry) afterKey.mem.read := by
    intro i hi
    have hit := caller_region_contains_offset _ g.entryTextValid i hi
    exact (afterKeyFrame _ (fun h => g.stackText _ h (.inl hit))).trans (g.entryLoaded i hi)
  have messageShaped : (⟨afterKey.regs.get .rbp, messageExtent⟩ : Region) = entryMessage s messageExtent := by
    rw [messagePtr]
    rfl
  have scratchShaped : (⟨afterKey.regs.get .r12, capacity⟩ : Region) = entryScratch s capacity := by
    rw [scratchPtr]
    rfl
  have blockShaped : (⟨afterKey.regs.get .rsp, 64⟩ : Region) = block := by
    rw [afterKeySP]
    rfl
  obtain ⟨header, padded, copier, prepared, headerRun, padRun, setup, copy, preparedPC, preparedLive, preparedDF,
    preparedSP, preparedScratch, preparedMAC, innerValue, preparedFrame, innerFacts⟩ :=
    entry_inner_list (routineAddress base entry) afterKey message k0 capacity messageExtent
      messageLayout messageFits msg cap room cap64 (by rw [scratchShaped]; exact g.scratchValid)
      (by rw [messageShaped]; exact g.messageValid) (by rw [blockShaped]; exact blockValid) g.entryTextValid
      (by rw [scratchShaped,messageShaped]; exact g.scratchMessage)
      (by rw [scratchShaped,blockShaped]; exact fun p h => g.stackScratch p ⟨blockInside p h.2,h.1⟩)
      (by rw [scratchShaped]; exact fun p h => g.scratchText p h.1 (.inl h.2))
      (by rw [afterKeySP, ← keyOut]; exact keyBytes)
      entryCode afterKeyPc (entryCanon 0xe9 (by decide +kernel)) afterKeyLive afterKeyDF
  have prepKeep (p : Val) (off : ¬ changed.Contains p) : prepared.mem.read p = afterKey.mem.read p := by
    apply preparedFrame
    rw [scratchPtr]
    exact off
  let fin := entryFinishCall prepared
  obtain ⟨finRdi, finRsi, finRdx, finRsp, finMem⟩ := entry_finish_arguments prepared
  have finSrc : fin.regs.get .rdi = s.regs.get .rdx + 8#64 :=
    finRdi.trans (congrArg (· + 8#64) (preparedScratch.trans scratchPtr))
  have finBlock : fin.regs.get .rsi = block.base := finRsi.trans (preparedSP.trans afterKeySP)
  have finMac : fin.regs.get .rdx = s.regs.get .rcx := finRdx.trans (preparedMAC.trans macPtr)
  have finSP : fin.regs.get .rsp = sp - 128#64 := by
    rw [finRsp, preparedSP, afterKeySP, blockBase, BitVec.sub_sub]
    rfl
  have finPC := entry_finish_target base prepared preparedPC
  have finLink : fin.mem.readSize .q (fin.regs.get .rsp) = routineAddress base entry + 0xfb#64 := by
    rw [finMem, finRsp, read64_write64, preparedPC, BitVec.add_assoc]
    rfl
  have finCall := entry_finish_call prepared preparedLive
    (by
      change canonical fin.rip = true
      rw [finPC]
      apply g.codeCanonical _ ∘ Or.inr ∘ Or.inr ∘ Or.inl
      have hit := caller_region_contains_offset _ g.finishTextValid 0 (by
        change 0 < (FinishProfile.x86Finish os fast).image.size
        cases os <;> cases fast <;> decide +kernel)
      simpa only [profileEntryFinishText, profileFinishText, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using hit)
  have finPush (p : Val) (off : ¬ push.Contains p) : fin.mem.read p = prepared.mem.read p := by
    rw [finMem, ← finRsp, finSP, ← pushBase]
    exact store64_outside _ _ _ _ (caller_outside_delta _ pushValid p off)
  let inner := hmacInner message k0 capacity
  have innerLayout := hmacInner_layout message k0 capacity enough
  have innerFit : inner.size ≤ capacity - 8 := Nat.le_refl _
  have innerRegion : finishInput fin (capacity - 8) = regionSlice (entryScratch s capacity) 8 (capacity - 8) := by
    simp [finishInput, finSrc, regionSlice, entryScratch]
  have encoded : EncodedByteList (byteView fin.mem) (fin.regs.get .rdi) inner := by
    have old : EncodedByteList (byteView prepared.mem) (fin.regs.get .rdi) inner := by
      rw [finSrc, ← scratchPtr]
      exact innerValue
    have validInner : (finishInput fin (capacity - 8)).Valid := by
      rw [innerRegion]
      exact regionSlice_valid _ _ _ g.scratchValid (by change 8 + (capacity - 8) ≤ capacity; omega)
    apply old.preserved innerLayout innerFit validInner
    intro p h
    have hInside : (entryScratch s capacity).Contains p := by
      change (finishInput fin (capacity - 8)).Contains p at h
      rw [innerRegion] at h
      exact regionSlice_inside _ _ _ g.scratchValid (by change 8 + (capacity - 8) ≤ capacity; omega) p h
    exact congrArg (fun b => some (none, b)) (finPush p
      (fun hit => g.stackScratch p ⟨pushInside p hit, hInside⟩))
  have keyAt (i : Fin 64) : fin.mem.read (fin.regs.get .rsi + BitVec.ofNat 64 i.val) = k0[i.val].toBitVec := by
    rw [finBlock]
    let p := block.base + BitVec.ofNat 64 i.val
    have hit := caller_region_contains_offset block blockValid i.val i.isLt
    have offPush : ¬ push.Contains p := fun h =>
      regionSlices_disjoint work (n - 128) 8 (n - 120) 64 stackValid (by omega) (by rw [scopeBytes]; omega) p ⟨pushRegion ▸ h, blockRegion ▸ hit⟩
    rw [finPush p offPush, prepKeep p (fun h => g.stackScratch p ⟨blockInside p hit,inScratch p room h⟩)]
    change afterKey.mem.read (block.base + BitVec.ofNat 64 i.val) = _
    rw [← keyOut]
    exact keyBytes i

  have finalCode (p : Val) (hit : ProfileEntryImages fast os base p) : fin.mem.read p = s.mem.read p := by
    rw [finPush p (fun h => g.stackText p (pushInside p h) hit),
      prepKeep p (fun h => g.scratchText p (inScratch p room h) hit)]
    exact afterKeyFrame p (fun h => g.stackText p h hit)
  have finGrants := profile_entry_finish_grants g enough encoded keyAt finPC preparedLive preparedDF
    finSrc finBlock finMac finSP finLink finalCode
  obtain ⟨afterFin, ranFinish⟩ := profile_finish_serial finGrants
  obtain ⟨after, body, finishLocal, finished, finishFrame⟩ := ranFinish
  let done := successState afterFin
  have doneSp : done.regs.get .rsp = sp - 120#64 := by
    simp (config := {decide := true}) only [done, successState, Regs.get_set_ne, finished.stack, finSP,
      BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl

  have finWork := (profile_entry_finish_frame_slice fast s fin finSP).symm
  have finOut : finishMac fin = entryMac s := by simp only [finishMac, entryMac, finMac]
  have afterFinFrame (p : Val) (offStack : ¬ work.Contains p) (offScratch : ¬ changed.Contains p)
      (offMac : ¬ (entryMac s).Contains p) : afterFin.mem.read p = s.mem.read p := by
    rw [finishFrame p (fun h => offStack (inside 0 fn (by omega) p (finWork ▸ h)))
      (by rwa [finOut]), finPush p (fun h => offStack (pushInside p h)),
      prepKeep p offScratch]
    exact afterKeyFrame p offStack
  have exitAddress : done.mem.readSize .q sp = s.mem.readSize .q sp := by
    apply Mem.readN_congr
    intro i hi
    let p := sp + BitVec.ofNat 64 i
    have h := caller_region_contains_offset _ g.returnValid i hi
    exact afterFinFrame p (outsideRet i hi) (fun e => g.returnScratch p ⟨h,inScratch p room e⟩)
      (fun e => g.returnMac p ⟨h,e⟩)
  have restoreSaved (i : Fin 6) : done.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i) := by
    refine (Mem.readN_congr _ _ _ 8 ?_).trans (frame_saved_word .entry s i)
    intro j hj
    let p := savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j
    have hit : saved.Contains p := by
      change saved.Contains (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset saved savedValid _ (by
        change savedOffset i + j < 48
        have := i.isLt
        unfold savedOffset
        omega)
    have h := hit
    rw [savedRegion] at h
    have noAlias (off bytes : Nat) (ordered : off + bytes ≤ n - 48) : ¬ (regionSlice work off bytes).Contains p :=
      fun e => regionSlices_disjoint work off bytes (profileEntryFrameBytes fast - 48) 48 stackValid ordered (by rw [scopeBytes]; omega) p ⟨e,h⟩
    have noW : ¬ changed.Contains p := fun e => g.stackScratch p ⟨savedInside p hit,inScratch p room e⟩
    have noMac : ¬ (entryMac s).Contains p := fun e => g.stackMac p ⟨savedInside p hit,e⟩
    change afterFin.mem.read p = _
    rw [finishFrame p (by rw [finWork]; exact noAlias 0 fn (by omega)) (by rwa [finOut]),
      finPush p (by rw [pushRegion]; exact noAlias (n - 128) 8 (by omega)), prepKeep p noW,
      keyFrame p (by rw [keyWork]; exact noAlias (n - (kn + 128)) kn (by omega))
        (by rw [keyArea]; rw [blockRegion]; exact noAlias (n - 120) 64 (by omega)),
      pushOutside p (by rw [pushRegion]; exact noAlias (n - 128) 8 (by omega)), front.memory]
  obtain ⟨out, leave, stack, link, success, running, _, registers, outMemory⟩ :=
    entry_return_frame s done finished.live doneSp g.returnCanonical exitAddress restoreSaved

  have pushAccess (i : Nat) (hi : i < 8) :
      canonical (push.base + BitVec.ofNat 64 i) = true ∧
      authority.writable (push.base + BitVec.ofNat 64 i) := by
    have hit := pushInside _ (caller_region_contains_offset push pushValid i hi)
    exact ⟨g.stackCanonical _ hit, g.stackWrite _ hit⟩
  have previous := fetchedFront
  have keySent := run_range_observes (.inl rfl) (previous.keeps_routine entry g.entryLoaded entryText)
    entryText entry_key_call_decoded enterKey (by
      have allowed := entry_key_setup_ready checked keyPC front.live (front.df.trans df) entryExec
        (by rw [keyRegister]; exact pushAccess)
      simpa only [entry_key_call_decoded, Option.getD_some] using allowed)
  have scratchWrite (off : Nat) (j : Nat) (fits : off + j < capacity) :
      canonical (s.regs.get .rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      authority.writable (s.regs.get .rdx + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (entryScratch s capacity) g.scratchValid (off + j) fits
    exact ⟨g.scratchCanonical _ hit, g.scratchWrite _ hit⟩
  have headerReady := entry_header_ready afterKey afterKeyPc afterKeyLive afterKeyDF entryExec
    (by rw [scratchPtr]; exact scratchRead) (by rw [messagePtr]; exact msgRead 16 (by omega))
    (by rw [scratchPtr]; exact fun j hj => scratchWrite 8 j (by omega))
    (by rw [scratchPtr]; exact fun j hj => scratchWrite 16 j (by omega))
    (by rw [scratchPtr]; exact fun j hj => scratchWrite 24 j (by omega))
  have headers := run_range_observes (.inl rfl) entryCode entryText inner_header_decoded headerRun
    (by simpa only [inner_header_decoded, Option.getD_some] using headerReady)
  have padRead (i : Nat) (hi : i < 64) :
      canonical (header.regs.get (sourceReg false) + BitVec.ofNat 64 i) = true ∧
      authority.readable (header.regs.get (sourceReg false) + BitVec.ofNat 64 i) := by
    change canonical (header.regs.get .rsp + BitVec.ofNat 64 i) = true ∧
      authority.readable (header.regs.get .rsp + BitVec.ofNat 64 i)
    rw [innerFacts.padKey, afterKeySP]
    have hit := blockInside _ (caller_region_contains_offset block blockValid i hi)
    exact ⟨g.stackCanonical _ hit, g.stackRead _ hit⟩
  have padWrite (i : Nat) (hi : i < 64) :
      canonical (padDestination header false + BitVec.ofNat 64 i) = true ∧
      authority.writable (padDestination header false + BitVec.ofNat 64 i) := by
    rw [innerFacts.padDest, scratchPtr]
    exact scratchWrite 32 i (by omega)
  have pads := run_range_observes (.inl rfl) (headers.keeps_routine entry entryCode entryText)
    entryText entry_pad_decoded padRun (pad_range_ready false base header authority
      innerFacts.headerLive innerFacts.headerDF innerFacts.padApart innerFacts.headerPC
      entryExec padRead padWrite)
  have throughPad := headers.append pads
  have readyCopy := entry_copy_setup_ready padded innerFacts.paddedPC innerFacts.paddedLive innerFacts.paddedDF
    entryExec (by rw [innerFacts.paddedMessage, messagePtr]; exact msgRead 8 (by omega))
    (by rw [innerFacts.paddedMessage, messagePtr]; exact msgRead 16 (by omega))
  have copying := run_range_observes (.inl rfl) (throughPad.keeps_routine entry entryCode entryText)
    entryText copy_setup_decoded setup (by simpa only [copy_setup_decoded, Option.getD_some] using readyCopy)
  have throughCopy := throughPad.append copying
  have copyRead (j : Nat) (hj : j < message.bytes.size) :
      canonical (copier.regs.get .rsi + BitVec.ofNat 64 j) = true ∧
      authority.readable (copier.regs.get .rsi + BitVec.ofNat 64 j) := by
    rw [innerFacts.copySource, messagePtr, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hit := caller_region_contains_offset (entryMessage s messageExtent) g.messageValid (message.offset + j) (by
      change message.offset + j < messageExtent
      have := messageLayout.2.2.1
      have := messageLayout.2.2.2
      omega)
    exact ⟨g.messageCanonical _ hit, g.messageRead _ hit⟩
  have copyWrite (j : Nat) (hj : j < message.bytes.size) :
      canonical (copier.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      authority.writable (copier.regs.get .rdi + BitVec.ofNat 64 j) := by
    rw [innerFacts.copyDest, scratchPtr]
    exact scratchWrite 96 j (by omega)
  have copied := copy_fetched_observes (r := entry) (off := 0xe9) copier (.inl rfl) repeat_decoded.1
    ⟨by decide, by decide +kernel⟩ innerFacts.copyPC
    (throughCopy.keeps_routine entry entryCode entryText) entryText
    (by rw [innerFacts.copyPC]; exact fetch_rights entryExec (by decide +kernel : 0xe9 + 2 ≤ entry.image.size))
    innerFacts.copyLive innerFacts.copyDF innerFacts.copyCount (by omega) innerFacts.copyApart copyRead copyWrite
  rw [innerFacts.copyResult] at copied
  have assembled := throughCopy.append copied
  have slot : prepared.regs.get .rsp - 8#64 = push.base := finRsp.symm.trans (finSP.trans pushBase.symm)
  have readyFinish := entry_finish_setup_ready prepared preparedPC preparedLive preparedDF entryExec
    (by rw [slot]; exact pushAccess)
  have enteredFinish := run_range_observes (.inl rfl)
    (assembled.keeps_routine entry entryCode entryText) entryText
    entry_finish_call_decoded finCall (by simpa only [entry_finish_call_decoded, Option.getD_some] using readyFinish)
  have afterFinishCode : entry.Loaded (routineAddress base entry) afterFin.mem.read := by
    intro i hi
    let p := routineAddress base entry + BitVec.ofNat 64 i
    have hit : ProfileEntryImages fast os base p :=
      .inl (caller_region_contains_offset _ g.entryTextValid i hi)
    exact (afterFinFrame p (fun h => g.stackText p h hit)
      (fun h => g.scratchText p (inScratch p room h) hit) (fun h => g.macText p h hit)).trans (g.entryLoaded i hi)
  have retPC : afterFin.rip = routineAddress base entry + 0xfb#64 := finished.pc.trans finLink
  have status := run_range_observes (.inl rfl) afterFinishCode
    entryText zero_status_decoded (entry_set_success afterFin finished.live)
    (entry_status_ready afterFin retPC finished.live finishLocal.direction entryExec)
  have donePC : done.rip = routineAddress base entry + 0x100#64 := by
    change afterFin.rip + 5#64 = _
    rw [retPC, BitVec.add_assoc]
    rfl
  have returned := fetchedReturn done out doneSp donePC finished.live finishLocal.direction
    (status.keeps_routine entry afterFinishCode entryText) leave
  have keySetup := entry_key_setup_events checked keyPC front.live
  rw [front.sp] at keySetup
  have headerEvents := entry_header_events afterKey afterKeyPc afterKeyLive
  rw [scratchPtr, messagePtr] at headerEvents
  have padEvents := (pad_code_facts false 8 header innerFacts.headerLive innerFacts.headerDF
    (by decide) innerFacts.padApart).2.2
  change _ = x86PadEvents false header.rip (header.regs.get .rsp) (header.regs.get .r12) 8 at padEvents
  have padScratch : header.regs.get .r12 = afterKey.regs.get .r12 := by
    have eq := Option.some.inj (headerRun.symm.trans (entry_inner_header afterKey afterKeyLive))
    rw [eq]
    simp (config := {decide := true}) [innerHeaderState, Regs.get_set_ne]
  rw [innerFacts.headerPC, innerFacts.padKey, afterKeySP, blockBase, padScratch, scratchPtr] at padEvents
  have copySetup := entry_copy_setup_events padded innerFacts.paddedPC innerFacts.paddedLive
  rw [innerFacts.paddedMessage, messagePtr] at copySetup
  have finishSetup := entry_finish_setup_events prepared preparedPC preparedLive
  rw [preparedSP, afterKeySP, blockBase] at finishSetup
  have statusEvents := entry_status_events afterFin retPC
  simp only [entry_key_call_decoded, inner_header_decoded, copy_setup_decoded,
    entry_finish_call_decoded, Option.getD_some, sp] at keySetup headerEvents padEvents copySetup finishSetup
  rw [keySetup] at keySent
  rw [headerEvents] at headers
  rw [padEvents] at pads
  rw [copySetup] at copying
  rw [innerFacts.copyPC, innerFacts.copySource, innerFacts.copyDest, messagePtr, scratchPtr] at copied
  rw [finishSetup] at enteredFinish
  rw [statusEvents] at status
  have firstSteps := previous.append keySent
  have middleSteps := (((headers.append pads).append copying).append copied).append enteredFinish
  have lastSteps := status.append returned
  let scope := profileEntryScope fast os base s keyExtent messageExtent capacity
  have keySource : keyInput keyCall keyExtent = entryInputKey s keyExtent := by simp [keyInput, entryInputKey, keyIn]
  have keySlot : keyReturn keyCall = push := by
    change (⟨keyCall.regs.get .rsp, 8⟩ : Region) = ⟨push.base, 8⟩
    rw [keySP, pushBase]
  have keyCoverage : NestedScope (profileKeyScope fast os (routineAddress base key) keyCall keyExtent) scope := by
    have write (p : Val) (h : (profileKeyScope fast os (routineAddress base key) keyCall keyExtent).exclusive p) :
        scope.exclusive p := by
      rcases h with stack | output
      · exact .inl (inside (n - (kn + 128)) kn (by omega) p (keyWork ▸ stack))
      · exact .inl (blockInside p (keyArea ▸ output))
    refine ⟨?_, write⟩
    rintro p ((source | code | sha | ret) | written)
    · exact .inl (.inr (.inl (keySource ▸ source)))
    · exact .inl (.inl (.inr (.inl code)))
    · exact .inl (.inl (.inr (.inr (.inr (profile_entry_key_sha_text fast os base ▸ sha)))))
    · exact .inr (.inl (pushInside p (keySlot ▸ ret)))
    · exact .inr (write p written)
  have finishKey : finishKey fin = block := by
    change (⟨fin.regs.get .rsi, 64⟩ : Region) = ⟨block.base, 64⟩
    rw [finBlock]
  have finishSlot : finishReturn fin = push := by
    change (⟨fin.regs.get .rsp, 8⟩ : Region) = ⟨push.base, 8⟩
    rw [finSP, pushBase]
  have finishCoverage : NestedScope (profileFinishScope fast os (routineAddress base finish) fin (capacity - 8)) scope := by
    have write (p : Val) (h : (profileFinishScope fast os (routineAddress base finish) fin (capacity - 8)).exclusive p) :
        scope.exclusive p := by
      rcases h with stack | output
      · exact .inl (inside 0 fn (by omega) p (finWork ▸ stack))
      · exact .inr (.inr (finOut ▸ output))
    refine ⟨?_, write⟩
    rintro p ((input | block | ret | code | sha) | written)
    · exact .inr (.inr (.inl (regionSlice_inside _ _ _ g.scratchValid
        (by change 8 + (capacity - 8) ≤ capacity; omega) p (innerRegion ▸ input))))
    · exact .inr (.inl (blockInside p (finishKey ▸ block)))
    · exact .inr (.inl (pushInside p (finishSlot ▸ ret)))
    · exact .inl (.inl (.inr (.inr (.inl code))))
    · exact .inl (.inl (.inr (.inr (.inr sha))))
    · exact .inr (write p written)
  refine ⟨out, .full enough front enterKey keyRun ⟨keySP, keyIn, keyOut.trans blockBase⟩ keyCoverage
    headerRun padRun setup copy finCall ⟨after, body, finishLocal, finished, finishFrame⟩ finGrants
    ⟨finSP, finSrc, finBlock.trans blockBase, finMac⟩ finishCoverage
    (entry_set_success afterFin finished.live) leave firstSteps middleSteps lastSteps, ?_⟩
  refine ⟨?_, running, stack, link, registers, ?_, ?_, ?_, ?_⟩
  · rw [success, hmacSha256, if_neg short]
    simp [done, successState, HmacResult.status, Regs.get_set_same]
  · exact fun h => False.elim (short h)
  · intro _
    rw [outMemory, show done.mem = afterFin.mem from rfl, ← finMac, finished.digest, hmacFinish_hmacInner]
  · intro _
    rw [outMemory, show done.mem = afterFin.mem from rfl, ← finSrc]
    apply encoded.preserved innerLayout innerFit finGrants.inputValid
    intro p h
    exact congrArg (fun b => some (none, b)) (finishFrame p (fun e => finGrants.stackInput p ⟨e,h⟩)
      (fun e => finGrants.macInput p ⟨e,h⟩))
  · intro p sw sc mac
    rw [outMemory]
    exact afterFinFrame p sw sc mac

end Crypto.HMACSHA256.X86_64
