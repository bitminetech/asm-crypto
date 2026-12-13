import Proofs.HMACSHA256.X86ScalarKeyLong
import Proofs.HMACSHA256.X86AcceleratedKeySchedule

namespace Crypto.HMACSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open KeyProfile

private theorem scalar_sha_scope (os : System) (base : Val) (s tested : Cpu) (input : ByteList) (extent : Nat)
    (auth : Authority) (entry : ProfileKeyCaller false os base s input extent auth)
    (stack : tested.regs.get .rsp = s.regs.get .rsp - 56#64)
    (src : tested.regs.get .rbx = s.regs.get .rdi) (dst : tested.regs.get .rbp = s.regs.get .rsi) :
    let target := relocatedKeyTarget os false base
    let call := profileSHAEnter false os base tested
    let outer := profileKeyScope false os base s extent
    (∀ p, (callBorrow target call extent).protected p → outer.protected p) ∧
    (∀ p, (callBorrow target call extent).exclusive p → outer.exclusive p) := by
  let target := relocatedKeyTarget os false base
  let call := profileSHAEnter false os base tested
  let work := profileKeyFrame false s
  obtain ⟨source, dest, stackAt, _⟩ := profile_sha_registers false os base tested
  have inReg : call.regs.get .rdi = s.regs.get .rdi := source.trans src
  have outReg : call.regs.get .rsi = s.regs.get .rsi := dest.trans dst
  have incoming : inputRegion call extent = keyInput s extent := by
    change (⟨call.regs.get .rdi, extent⟩ : Region) = _
    rw [inReg]
    rfl
  have outgoing : outputRegion call = regionSlice (keyOutput s) 0 32 := by
    change (⟨call.regs.get .rsi, 32⟩ : Region) = _
    rw [outReg]
    simp [regionSlice, keyOutput]
  have frame : (⟨frameBase call, 504⟩ : Region) = regionSlice work 0 504 := by
    change (⟨(profileSHAEnter false os base tested).regs.get .rsp - 504#64, 504⟩ : Region) = _
    rw [stackAt, stack, BitVec.sub_sub, BitVec.sub_sub]
    exact (stackRegion_slice _ 568 0 504 (by decide)).symm
  have slot : (⟨call.regs.get .rsp, 8⟩ : Region) = regionSlice work 504 8 := by
    change (⟨(profileSHAEnter false os base tested).regs.get .rsp, 8⟩ : Region) = _
    rw [stackAt, stack, BitVec.sub_sub]
    exact (stackRegion_slice _ 568 504 8 (by decide)).symm
  have valid := stackRegion_valid _ 568 entry.available
  have belongs (off n : Nat) (fits : off + n ≤ 568) (p : Val) (inside : (regionSlice work off n).Contains p) :
      work.Contains p := regionSlice_inside _ _ _ valid fits p inside
  have exclusive (p : Val) (owns : (callBorrow target call extent).exclusive p) :
      (profileKeyScope false os base s extent).exclusive p := by
    rcases owns with digest | scratch
    · exact .inr (regionSlice_inside _ 0 32 entry.outputValid (by change 32 ≤ 64; decide) p
        (outgoing ▸ digest))
    · exact .inl (belongs 0 504 (by decide) p (frame ▸ scratch))
  refine ⟨?_, exclusive⟩
  rintro p ((source | code | ret) | writes)
  · exact .inl (.inl (incoming ▸ source))
  · exact .inl (.inr (.inr (.inl code)))
  · exact .inr (.inl (belongs 504 8 (by decide) p (slot ▸ ret)))
  · exact .inr (exclusive p writes)

theorem scalar_key_long_scheduled (os : System) (base : Val) (s : Cpu) (input : ByteList) (extent : Nat)
    (auth : Authority) (entry : ProfileKeyCaller false os base s input extent auth)
    (long : 64 < input.bytes.size) (env : Environment (profileKeyScope false os base s extent)) (tick : Nat) :
    let routine := x86Key os false
    let proofAuth := profileKeyAuthority false os base s extent auth
    let scope := profileKeyScope false os base s extent
    let front := keyFrontEvents (acceleratedKeyModelBase base) s ++ profileKeyInvokeEvents false os base (s.regs.get .rsp - 56#64)
    let suffix := frameReturnEvents .key (base + 0x44#64) (s.regs.get .rsp - 56#64)
    let target := relocatedKeyTarget os false base
    ∃ (tested entered enteredActual afterActual out : Cpu) (shaEvents : List Event),
      tested.rip = base + 0x39#64 ∧ tested.regs.get .rsp = s.regs.get .rsp - 56#64 ∧
      tested.regs.get .rbx = s.regs.get .rdi ∧ tested.regs.get .rbp = s.regs.get .rsi ∧
      entered = profileSHAEnter false os base tested ∧
      (entered.mem.readSize .q (entered.regs.get .rsp) = base + 0x44#64) ∧
      shaEvents = callEvents target entered input ∧
      ProfileScheduledSteps routine base proofAuth env tick s front enteredActual ∧
      (∀ e ∈ front, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      ScheduledExecution target env (tick + front.length) enteredActual shaEvents afterActual ∧
      (∀ e ∈ shaEvents, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      ProfileScheduledSteps routine base proofAuth env (tick + front.length + shaEvents.length) afterActual suffix out ∧
      (∀ e ∈ suffix, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      ProfileKeyResult false s out input scope ∧ platformState out = platformState s := by
  obtain ⟨tested, entered, after, serial, shaEvents, before, pc, sp, src, dst, rfl, _, hash, following,
    outSP, outIP, live, df, status, saved, bytes, frame⟩ :=
    scalar_key_long_first_return os base s input extent auth entry long
  let front := keyFrontEvents (acceleratedKeyModelBase base) s ++ profileKeyInvokeEvents false os base (s.regs.get .rsp - 56#64)
  let call := profileSHAEnter false os base tested
  let scope := profileKeyScope false os base s extent
  have scopeProof := profile_scope_proof false os base s extent auth
  have beforeOwned := before.borrowed_accesses scopeProof
  have afterOwned := following.borrowed_accesses scopeProof
  obtain ⟨startMemory, scheduledFront, preservedFront⟩ :=
    before.schedule env beforeOwned tick s.mem (KeepsBorrowed.refl _ _)
  have frontActual : ProfileScheduledSteps (x86Key os false) base (profileKeyAuthority false os base s extent auth)
      env tick s front {call with mem := startMemory} :=
    Eq.mp (congrArg (fun start => ProfileScheduledSteps (x86Key os false) base
      (profileKeyAuthority false os base s extent auth) env tick start front
      {call with mem := startMemory}) (replace_self s)) scheduledFront
  have ⟨protectedInside, exclusiveInside⟩ := scalar_sha_scope os base s tested input extent auth entry sp src dst
  have nestedOwned (e : Event) (he : e ∈ shaEvents) : CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
    have own := hash.owned e he
    exact ⟨fun p h => protectedInside p (own.1 p h), fun p h => exclusiveInside p (own.2.1 p h), own.2.2⟩
  obtain ⟨hashMemory, hashSchedule, hashPreserved⟩ :=
    hash.execution.schedule env nestedOwned (tick + front.length) startMemory preservedFront
  obtain ⟨finalMemory, finalSchedule, finalPreserved⟩ :=
    following.schedule env afterOwned (tick + front.length + shaEvents.length) hashMemory hashPreserved
  have platform := following.platform.trans (hash.platform.trans before.platform)
  have returnSlot : call.mem.readSize .q (call.regs.get .rsp) = base + 0x44#64 := by
    obtain ⟨_, _, spAt, pushed⟩ := profile_sha_registers false os base tested
    change (profileSHAEnter false os base tested).mem.readSize .q ((profileSHAEnter false os base tested).regs.get .rsp) = _
    rw [pushed, spAt, read64_write64, pc, BitVec.add_assoc]
    rfl
  exact ⟨tested, call, {call with mem := startMemory}, {after with mem := hashMemory}, {serial with mem := finalMemory},
    shaEvents, pc, sp, src, dst, rfl, returnSlot, hash.publicTrace, frontActual, beforeOwned, hashSchedule, nestedOwned,
    finalSchedule, afterOwned, ⟨outSP, outIP, live, df, status, saved,
      (fun i => (finalPreserved _ (profile_key_block_owned false os base s extent entry.outputValid i)).trans (bytes i)),
      (fun p keep offStack offOut => (finalPreserved p keep).trans (frame p offStack offOut))⟩, platform⟩

end Crypto.HMACSHA256.X86_64
