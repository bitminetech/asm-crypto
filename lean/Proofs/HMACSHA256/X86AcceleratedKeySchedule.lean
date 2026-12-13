import Proofs.HMACSHA256.X86AcceleratedKeyShort
import Proofs.HMACSHA256.X86AcceleratedKeyLong
import Proofs.HMACSHA256.X86ProfileSchedule

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open KeyProfile

theorem profile_scope_proof (fast : Bool) (os : System) (base : Val) (s : Cpu) (extent : Nat) (auth : Authority) :
    ScopedAuthority (profileKeyScope fast os base s extent) (profileKeyAuthority fast os base s extent auth) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem replace_self (s : Cpu) : {s with mem := s.mem} = s := by cases s; rfl

structure ProfileKeyResult (fast : Bool) (s out : Cpu) (input : ByteList) (scope : BorrowScope) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  returnPC : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : out.ms = none
  direction : out.flags.df = s.flags.df
  status : out.regs.get .rax = 0
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  bytes : ∀ i : Fin 64, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hmacKey input)[i.val].toBitVec
  frame : ∀ p, scope.protected p → ¬ (profileKeyFrame fast s).Contains p → ¬ (keyOutput s).Contains p →
    out.mem.read p = s.mem.read p

theorem profile_key_block_owned (fast : Bool) (os : System) (base : Val) (s : Cpu) (extent : Nat)
    (valid : (keyOutput s).Valid) (i : Fin 64) :
    (profileKeyScope fast os base s extent).protected (s.regs.get .rsi + BitVec.ofNat 64 i.val) :=
  .inr (.inr (caller_region_contains_offset (keyOutput s) valid i.val i.isLt))

theorem profile_key_short_scheduled (fast : Bool) (os : System) (base : Val) (s : Cpu) (input : ByteList) (extent : Nat)
    (auth : Authority) (entry : ProfileKeyCaller fast os base s input extent auth)
    (short : input.bytes.size ≤ 64) (env : Environment (profileKeyScope fast os base s extent)) (tick : Nat) :
    ∃ out, ProfileScheduledSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent auth)
      env tick s (acceleratedKeyShortEvents base s input) out ∧
      (∀ e ∈ acceleratedKeyShortEvents base s input,
        CallAccess (profileKeyScope fast os base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      ProfileKeyResult fast s out input (profileKeyScope fast os base s extent) ∧ platformState out = platformState s := by
  obtain ⟨serial, run, stack, pc, live, df, status, saved, bytes, frame⟩ :=
    profile_key_short_first_return fast os base s input extent auth entry short
  have owned := run.borrowed_accesses (profile_scope_proof fast os base s extent auth)
  obtain ⟨memory, schedule, same⟩ := run.schedule env owned tick s.mem (KeepsBorrowed.refl _ _)
  have scheduled : ProfileScheduledSteps (x86Key os fast) base (profileKeyAuthority fast os base s extent auth)
      env tick s (acceleratedKeyShortEvents base s input) {serial with mem := memory} :=
    Eq.mp (congrArg (fun start => ProfileScheduledSteps (x86Key os fast) base
      (profileKeyAuthority fast os base s extent auth) env tick start
      (acceleratedKeyShortEvents base s input) {serial with mem := memory}) (replace_self s)) schedule
  exact ⟨{serial with mem := memory}, scheduled, owned, ⟨stack, pc, live, df, status, saved,
    (fun i => (same _ (profile_key_block_owned fast os base s extent entry.outputValid i)).trans (bytes i)),
    (fun p protectedCell offStack offOut => (same p protectedCell).trans (frame p offStack offOut))⟩, run.platform⟩

abbrev AcceleratedKeyResult := ProfileKeyResult true
abbrev accelerated_key_short_scheduled := profile_key_short_scheduled true

def acceleratedSHAEnvironment {scope : BorrowScope} (env : Environment scope) :
    Crypto.X86_64.SHA.Environment scope.protected where
  memory := env.memory
  protects := fun tick s p hp => (env.keeps tick s p hp).symm

private theorem sha_scope (os : System) (base : Val) (s tested : Cpu) (input : ByteList) (extent : Nat)
    (auth : Authority) (entry : AcceleratedKeyCaller os base s input extent auth)
    (stack : tested.regs.get .rsp = s.regs.get .rsp - 56#64)
    (src : tested.regs.get .rbx = s.regs.get .rdi) (dst : tested.regs.get .rbp = s.regs.get .rsi) :
    let target := relocatedKeyTarget os true base
    let call := acceleratedSHAEnter os base tested
    let outer := acceleratedKeyScope os base s extent
    (∀ p, Crypto.X86_64.SHA.protectedBytes target call extent p → outer.protected p) ∧
    (∀ p, (Crypto.X86_64.SHA.borrowScope target call extent).exclusive p → outer.exclusive p) := by
  let target := relocatedKeyTarget os true base
  let call := acceleratedSHAEnter os base tested
  let memory := Crypto.X86_64.SHA.callMemory target call extent
  let work := acceleratedKeyFrame s
  obtain ⟨source, dest, stackAt, _⟩ := accelerated_sha_registers os base tested
  have inputPtr := source.trans src
  have outputPtr := dest.trans dst
  have inputRegion : memory.input = keyInput s extent := by
    change (⟨(acceleratedSHAEnter os base tested).regs.get .rdi, extent⟩ : Region) = _
    rw [inputPtr]
    rfl
  have outputRegion : memory.digest = regionSlice (keyOutput s) 0 32 := by
    change (⟨(acceleratedSHAEnter os base tested).regs.get .rsi, 32⟩ : Region) = _
    simp [outputPtr, regionSlice, keyOutput]
  have frameRegion : memory.frame = regionSlice work 0 136 := by
    change (⟨(acceleratedSHAEnter os base tested).regs.get .rsp - 136#64, 136⟩ : Region) = _
    rw [stackAt, stack, BitVec.sub_sub, BitVec.sub_sub]
    exact (stackRegion_slice _ 200 0 136 (by decide)).symm
  have slotRegion : Crypto.X86_64.SHA.returnSlot call = regionSlice work 136 8 := by
    change (⟨(acceleratedSHAEnter os base tested).regs.get .rsp, 8⟩ : Region) = _
    rw [stackAt, stack, BitVec.sub_sub]
    exact (stackRegion_slice _ 200 136 8 (by decide)).symm
  have valid := stackRegion_valid _ 200 entry.available
  have belongs (off n : Nat) (fits : off + n ≤ 200) (p : Val) (inside : (regionSlice work off n).Contains p) :
      work.Contains p := regionSlice_inside _ _ _ valid fits p inside
  have exclusive (p : Val) (owns : memory.scope.exclusive p) : (acceleratedKeyScope os base s extent).exclusive p := by
    rcases owns with out | frame
    · exact .inr (regionSlice_inside _ 0 32 entry.outputValid (by change 32 ≤ 64; decide) p
        (by rw [← outputRegion]; exact out))
    · exact .inl (belongs 0 136 (by decide) p (by rw [← frameRegion]; exact frame))
  refine ⟨?_, exclusive⟩
  rintro p (((inputByte | codeByte) | writes) | slotByte)
  · exact .inl (.inl (inputRegion ▸ inputByte))
  · exact .inl (.inr (.inr (.inl codeByte)))
  · exact .inr (exclusive p writes)
  · exact .inr (.inl (belongs 136 8 (by decide) p (by rw [← slotRegion]; exact slotByte)))

theorem accelerated_key_long_scheduled (os : System) (base : Val) (s : Cpu) (input : ByteList) (extent : Nat)
    (auth : Authority) (entry : AcceleratedKeyCaller os base s input extent auth)
    (long : 64 < input.bytes.size) (env : Environment (acceleratedKeyScope os base s extent)) (tick : Nat) :
    let r := x86Key os true
    let proofAuthority := acceleratedKeyAuthority os base s extent auth
    let front := keyFrontEvents (acceleratedKeyModelBase base) s ++ acceleratedKeyInvokeEvents os base (s.regs.get .rsp - 56#64)
    let suffix := frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)
    let target := relocatedKeyTarget os true base
    let fuel := (Crypto.X86_64.SHA.nativeCallCode input.bytes).length
    ∃ (tested entered after enteredActual afterActual out : Cpu) (shaEvents : List Crypto.X86_64.SHA.Event),
      tested.rip = base + 0x39#64 ∧ tested.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      tested.regs.get .rbx = s.regs.get .rdi ∧ tested.regs.get .rbp = s.regs.get .rsi ∧
      entered = acceleratedSHAEnter os base tested ∧
      Crypto.X86_64.SHA.CallerEntry target entered input extent auth ∧
      Crypto.X86_64.SHA.runObserved target fuel entered = some (after, shaEvents) ∧
      shaEvents.map Crypto.X86_64.SHA.Event.instruction = Crypto.X86_64.SHA.nativeCallCode input.bytes ∧
      Crypto.X86_64.SHA.NativeResult entered after input.bytes ∧
      ProfileScheduledSteps r base proofAuthority env tick s front enteredActual ∧
      (∀ e ∈ front, CallAccess (acceleratedKeyScope os base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      Crypto.X86_64.SHA.runScheduled target (acceleratedSHAEnvironment env) fuel (tick + front.length)
        enteredActual = some (afterActual, shaEvents) ∧
      (∀ e ∈ shaEvents, CallAccess (acceleratedKeyScope os base s extent) e.report) ∧
      ProfileScheduledSteps r base proofAuthority env (tick + front.length + shaEvents.length) afterActual suffix out ∧
      (∀ e ∈ suffix, CallAccess (acceleratedKeyScope os base s extent) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      AcceleratedKeyResult s out input (acceleratedKeyScope os base s extent) ∧
      Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform s := by
  obtain ⟨tested, entered, after, serial, shaEvents, before, pc, sp, src, dst, rfl, callee, observed, tape, result, following,
    outSP, outIP, live, df, status, saved, bytes, frame⟩ :=
    accelerated_key_long_first_return os base s input extent auth entry long
  let front := keyFrontEvents (acceleratedKeyModelBase base) s ++ acceleratedKeyInvokeEvents os base (s.regs.get .rsp - 56#64)
  let target := relocatedKeyTarget os true base
  let call := acceleratedSHAEnter os base tested
  let outer := acceleratedKeyScope os base s extent
  have scopeProof := profile_scope_proof true os base s extent auth
  have beforeOwned := before.borrowed_accesses scopeProof
  have afterOwned := following.borrowed_accesses scopeProof
  obtain ⟨startMemory, scheduledFront, preservedFront⟩ :=
    before.schedule env beforeOwned tick s.mem (KeepsBorrowed.refl _ _)
  have frontActual : ProfileScheduledSteps (x86Key os true) base (acceleratedKeyAuthority os base s extent auth)
      env tick s front {call with mem := startMemory} :=
    Eq.mp (congrArg (fun start => ProfileScheduledSteps (x86Key os true) base
      (acceleratedKeyAuthority os base s extent auth) env tick start front
      {call with mem := startMemory}) (replace_self s)) scheduledFront
  have nested := sha_scope os base s tested input extent auth entry sp src dst
  have hashGrants := callee.trace_authority (Crypto.X86_64.SHA.native_observed_data_footprint callee.native observed tape)
  have code (j : Nat) (hj : j < Crypto.X86_64.SHA.functionBytes) :
      Crypto.X86_64.SHA.protectedBytes target call extent (target + BitVec.ofNat 64 j) :=
    .inl (.inl (.inr (caller_region_contains_offset _ callee.memory.imageValid j
      (Nat.lt_of_lt_of_le hj (show Crypto.X86_64.SHA.functionBytes ≤ Crypto.X86_64.SHA.image.size by decide +kernel)))))
  have localHash (e : Crypto.X86_64.SHA.Event) (he : e ∈ shaEvents) :
      Crypto.X86_64.SHA.localForm e.instruction = true := by
    have listed : e.instruction ∈ Crypto.X86_64.SHA.nativeCallCode input.bytes := by
      rw [← tape]
      exact List.mem_map_of_mem he
    exact List.all_eq_true.mp (Crypto.X86_64.SHA.native_tape_local input.bytes) _ listed
  have hashReads : Crypto.X86_64.SHA.TraceReads outer.protected shaEvents :=
    fun e he p hp => nested.1 _ (hashGrants.reads e he p hp).1
  obtain ⟨afterActual, hash, cpu, hashCells⟩ := Crypto.X86_64.SHA.runObserved.replay
    (acceleratedSHAEnvironment env) (fun j hj => nested.1 _ (code j hj)) observed localHash hashReads
    (tick + front.length) startMemory (fun p hp => (preservedFront p hp).symm)
  have hashOwned (e : Crypto.X86_64.SHA.Event) (he : e ∈ shaEvents) : CallAccess outer e.report := by
    have fetched (event : Crypto.X86_64.SHA.Event) (seen : event ∈ shaEvents) (j : Nat) (hj : j < event.instruction.len) :
        Crypto.X86_64.SHA.protectedBytes target call extent (event.observation.pc + BitVec.ofNat 64 j) := by
      obtain ⟨off, bound, addr⟩ := Crypto.X86_64.SHA.runObserved.fetch_footprint observed event seen j hj
      rw [addr]
      exact code off bound
    have owned := hashGrants.call_access fetched he
    refine ⟨?_, fun p hp => nested.2 p (owned.2.1 p hp), owned.2.2⟩
    intro p hp
    rcases hp with ⟨j, hj, rfl⟩ | data
    · exact nested.1 _ (fetched e he j hj)
    · exact nested.1 _ (hashGrants.reads e he p data).1
  obtain ⟨memory, epilogue, preserved⟩ :=
    following.schedule env afterOwned (tick + front.length + shaEvents.length) afterActual.mem
      (fun p hp => (hashCells p hp).symm)
  have epilogueActual : ProfileScheduledSteps _ _ _ env (tick + front.length + shaEvents.length) afterActual _ _ :=
    cpu.symm ▸ epilogue
  have stable {a b : Cpu} (same : platformState a = platformState b) :
      Crypto.X86_64.SHA.stablePlatform a = Crypto.X86_64.SHA.stablePlatform b :=
    congrArg (fun p => (p.1, p.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2)) same
  have hashSteps := Crypto.X86_64.SHA.runObserved.toSteps observed
  rw [tape] at hashSteps
  have platform := (stable following.platform).trans
    ((hashSteps.toLoaded.platform (Crypto.X86_64.SHA.native_tape_platform input.bytes)).trans (stable before.platform))
  exact ⟨tested, call, after, {call with mem := startMemory}, afterActual, {serial with mem := memory}, shaEvents,
    pc, sp, src, dst, rfl, callee, observed, tape, result, frontActual, beforeOwned, hash, hashOwned,
    epilogueActual, afterOwned, ⟨outSP, outIP, live, df, status, saved,
      (fun i => (preserved _ (profile_key_block_owned true os base s extent entry.outputValid i)).trans (bytes i)),
      (fun p protectedCell offStack offOut => (preserved p protectedCell).trans (frame p offStack offOut))⟩, platform⟩

end Crypto.HMACSHA256.X86_64
