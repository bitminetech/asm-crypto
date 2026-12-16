import Proofs.KzgBitReversal.X86Equal

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event ReportedAccess platformState)

private theorem Invocation.codeAt {base : Val} (c : Invocation base) (n : Nat) (inside : n < 152) :
    (codeRegion base).Contains (base + BitVec.ofNat 64 n) :=
  caller_region_contains_offset _ c.codeExtent _ inside

private theorem Invocation.legal {base : Val} (c : Invocation base) : CodeCanonical base :=
  fun n hi => (c.codeAccess _ (c.codeAt n hi)).1

private abbrev Invocation.borrow {base : Val} (c : Invocation base) : BorrowScope :=
  callScope base c.bits c.stride c.cpu

private def Invocation.clipped {base : Val} (c : Invocation base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ c.borrow.protected p,
    fun p => c.authority.writable p ∧ c.borrow.exclusive p,
    fun p => c.authority.executable p ∧ (codeRegion base).Contains p⟩

private theorem Invocation.codeGrants {base : Val} (c : Invocation base) : CodeGrants base c.clipped := by
  refine ⟨?_, ?_⟩
  · intro j inside
    have used := c.codeAt j (by simpa only [image_length] using inside)
    exact ⟨(c.codeAccess _ used).1, (c.codeAccess _ used).2, used⟩
  · intro p exe write
    rcases write.2 with h | h
    · exact c.arrayCode p ⟨h, exe.2⟩
    · apply c.stackCode p ⟨?_, exe.2⟩
      exact ⟨h.1, by have bound := h.2; change p.toNat < (stackRegion c.cpu).base.toNat + 56 at bound; change p.toNat < (stackRegion c.cpu).base.toNat + 64; omega⟩

private theorem Invocation.scoped {base : Val} (c : Invocation base) : ScopedAuthority c.borrow c.clipped :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

private theorem Invocation.inputGrant {base : Val} (c : Invocation base) (r : GPR)
    (which : r ∈ [GPR.rsi, GPR.rdx]) : WordGrant c.clipped false (c.cpu.regs.get r) := by
  intro j fit
  have valid := c.inputsValid r which
  have inside := caller_region_contains_offset _ valid j fit
  obtain ⟨canonical, readable⟩ := c.inputsRead r which _ inside
  refine ⟨canonical, readable, .inl (.inr (.inr ?_))⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl
  · exact .inl inside
  · exact .inr inside

private theorem Invocation.stackGrants {base : Val} (c : Invocation base) :
    ∀ p, (stackRegion c.cpu).Contains p → canonical p = true ∧ c.clipped.readable p := by
  intro p inStack
  obtain ⟨canonical, readable⟩ := c.readStack p inStack
  refine ⟨canonical, readable, ?_⟩
  by_cases scratch : (scratchRegion c.cpu).Contains p
  · exact .inr (.inr scratch)
  · apply Or.inl
    apply Or.inr
    apply Or.inl
    have lower := inStack.1
    have upper := inStack.2
    have valid := c.stackExtent
    change (stackRegion c.cpu).base.toNat ≤ p.toNat at lower
    change p.toNat < (stackRegion c.cpu).base.toNat + 64 at upper
    change (stackRegion c.cpu).base.toNat + 64 ≤ 2 ^ 64 at valid
    have atLink := congrArg BitVec.toNat (link_address c.cpu)
    rw [BitVec.toNat_add] at atLink
    change _ = ((_ : Nat) + 56) % 2 ^ 64 at atLink
    rw [Nat.mod_eq_of_lt (by omega)] at atLink
    have beyond : (stackRegion c.cpu).base.toNat + 56 ≤ p.toNat := by
      by_contra! h
      exact scratch ⟨lower, h⟩
    exact ⟨by change (c.cpu.regs.get .rsp).toNat ≤ p.toNat; omega,
      by change p.toNat < (c.cpu.regs.get .rsp).toNat + 8; omega⟩

private theorem Invocation.writeGrants {base : Val} (c : Invocation base) :
    ∀ j < 56, let p := (stackRegion c.cpu).base + BitVec.ofNat 64 j
      canonical p = true ∧ c.clipped.writable p := by
  intro j inside
  have valid : (scratchRegion c.cpu).Valid := by
    have full := c.stackExtent
    change (stackRegion c.cpu).base.toNat + 64 ≤ 2 ^ 64 at full
    change (stackRegion c.cpu).base.toNat + 56 ≤ 2 ^ 64
    omega
  have holds := caller_region_contains_offset _ valid _ inside
  have grant := c.writeScratch _ holds
  exact ⟨grant.1, grant.2, .inr holds⟩

private theorem Invocation.arenaGrants {base : Val} (c : Invocation base) :
    ArenaGrants c.clipped (c.cpu.regs.get .rdi) c.bits c.stride := by
  intro i j inside
  dsimp only
  have contains (k : Nat) (byte : k < 8) :
      (arena (c.cpu.regs.get .rdi) c.bits c.stride).Contains
        (c.cpu.regs.get .rdi + BitVec.ofNat 64 (i.val * c.stride + (8 * j + k))) := by
    exact address_in_arena c.arrayExtent i ⟨8 * j + k, by omega⟩
  constructor <;> intro k byte
  all_goals rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  all_goals have grant := c.arrayAccess _ (contains k byte)
  · exact ⟨grant.1, grant.2.1, .inr (.inl (contains k byte))⟩
  · exact ⟨grant.1, grant.2.2, .inl (contains k byte)⟩

private theorem Replay.borrow_frame {bytes : List (Array UInt8)} {base : Val} {rights : Authority}
    {s t : Cpu} {code : List Instr} {events : List Event} (run : Replay bytes base rights s code events t)
    {borrow : BorrowScope} (allowed : ScopedAuthority borrow rights) (p : Val)
    (outside : ¬borrow.exclusive p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i code trace data live fetched form observed grants later ih =>
    obtain ⟨effect, touches, memory, _⟩ := local_memory_effect i s s.mem data form live observed (fun _ _ => rfl)
    have noStore : ¬effect.touches p := by
      intro hit
      obtain ⟨access, recorded, writes, atByte⟩ := touches _ hit
      have owns := authorized_event (event := (s.rip, i, data)) allowed
        (fun addr access => (grants.1 addr access).2)
        (fun a seen addr access => (grants.2 a seen addr access).2)
      exact outside (owns.2.1 p ⟨access, recorded, writes, atByte⟩)
    exact ih.trans (by rw [memory, effect.frame _ _ noStore])

private theorem Replay.ambient {bytes : List (Array UInt8)} {base : Val} {inner outer : Authority}
    {s t : Cpu} {ops events} (path : Replay bytes base inner s ops events t)
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer) : Replay bytes base outer s ops events t := by
  induction path with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih

private theorem entered_frame (s : Cpu) :
    (entered s).regs.get .rdi = s.regs.get .rdi ∧ (entered s).regs.get .rsp = s.regs.get .rsp ∧
    (entered s).regs.get .rsi = s.mem.readSize .q (s.regs.get .rsi) ∧
    (entered s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rdx) := by
  simp (config := {decide := true}) [entered, Regs.get_set_ne, Regs.get_set_same]

private theorem entered_stack (s : Cpu) : stackRegion (entered s) = stackRegion s := by
  simp [stackRegion, (entered_frame s).2.1]

private theorem entered_saved (s : Cpu) (i : Fin 6) :
    (entered s).regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i) := by
  have ne1 : Crypto.X86_64.savedReg i ≠ .rsi := by revert i; decide +kernel
  have ne2 : Crypto.X86_64.savedReg i ≠ .rdx := by revert i; decide +kernel
  simp [entered, Regs.get_set_ne, ne1.symm, ne2.symm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in

structure NativeResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  entriesEq : entries (bits := c.bits) (stride := c.stride) (c.cpu.regs.get .rdi) out.mem.read =
    reference (entries (c.cpu.regs.get .rdi) c.cpu.mem.read)
  outside : ∀ p, ¬(callScope base c.bits c.stride c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p
  abi : Restored c.cpu out
  platform : platformState out = platformState c.cpu

theorem reversal_result {base : Val} (c : Invocation base) :
    ∃ serial events, Replay x86Instructions base c.authority c.cpu (callCode c.bits c.stride) events serial ∧
      events.length ≤ stepBound c.bits c.stride ∧ NativeResult c serial := by
  let start := entered c.cpu
  obtain ⟨first, enterPath⟩ := enter_replay c.cpu c.pc c.live c.loaded c.codeGrants
    (c.inputGrant .rsi (by simp)) (c.inputGrant .rdx (by simp))
  obtain ⟨state, stack, order, size⟩ := entered_frame c.cpu
  have atStart : start.rip = base + 6#64 := congrArg (· + 6#64) c.pc
  have ret : canonical (start.mem.readSize .q (start.regs.get .rsp)) = true := by rw [stack]; exact c.returnCanonical
  have extent : (arena (start.regs.get .rdi) c.bits c.stride).Valid := by rw [state]; exact c.arrayExtent
  have stackExtent : (stackRegion start).Valid := by rw [entered_stack]; exact c.stackExtent
  have disjoint : (arena (start.regs.get .rdi) c.bits c.stride).Disjoint (stackRegion start) := by
    rw [state, entered_stack]
    exact c.arrayStack
  obtain ⟨body, scan⟩ := invocation_replay c.bits c.stride start atStart c.live c.legal ret
    c.bitsFit c.strideFit c.multiple (order.trans c.length) (size.trans c.size) extent stackExtent disjoint
    c.loaded c.codeGrants (by simpa only [entered_stack] using c.writeGrants)
    (by simpa only [entered_stack] using c.stackGrants) (by rw [state]; exact c.arenaGrants)
  have effect := serial_call c.bits c.stride start atStart c.live c.legal ret c.bitsFit c.strideFit
    c.multiple (order.trans c.length) (size.trans c.size) extent stackExtent disjoint
  let replay := enterPath.append scan
  let physical := replay.ambient (outer := c.authority) ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  refine ⟨_,first ++ body,physical,physical.event_count.le.trans (call_bound _ _),
    ?_,replay.borrow_frame c.scoped,?_,replay.keeps_platform⟩
  · have values := effect.values
    rw [state] at values
    exact values
  · refine ⟨effect.abi.status,?_,?_,effect.abi.live,?_⟩
    · rw [effect.abi.link,stack]; rfl
    · rw [effect.abi.stack,stack]
    · intro i
      exact (effect.abi.saved i).trans (entered_saved c.cpu i)

theorem reversal_pair {base : Val} (a b : Invocation base)
    (bits : a.bits = b.bits) (stride : a.stride = b.stride)
    (array : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (n : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (size : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx) :
    ∃ s t events, Replay x86Instructions base a.authority a.cpu (callCode a.bits a.stride) events s ∧
      Replay x86Instructions base b.authority b.cpu (callCode b.bits b.stride) events t ∧
      events.length ≤ stepBound a.bits a.stride ∧ NativeResult a s ∧ NativeResult b t := by
  obtain ⟨s,eventsA,runA,bound,first⟩ := reversal_result a
  obtain ⟨t,eventsB,runB,_,second⟩ := reversal_result b
  have trace : eventsA = eventsB := by
    rw [runA.observations_eq, runB.observations_eq, callCode, callCode, ← bits, ← stride,
      observations_append, observations_append, enter_observes a.cpu a.live, enter_observes b.cpu b.live,
      a.pc, b.pc, n, size, enter_effect a.cpu a.live, enter_effect b.cpu b.live]
    obtain ⟨aState, aStack, aN, aSize⟩ := entered_frame a.cpu
    obtain ⟨bState, bStack, bN, bSize⟩ := entered_frame b.cpu
    have equalBody := invocation_trace a.bits a.stride (s := entered a.cpu) (t := entered b.cpu)
      (congrArg (· + 6#64) a.pc) (congrArg (· + 6#64) b.pc) a.live b.live a.legal
      (by rw [aStack]; exact a.returnCanonical) (by rw [bStack]; exact b.returnCanonical)
      a.bitsFit a.strideFit a.multiple (aN.trans a.length) (by rw [bits]; exact bN.trans b.length)
      (aSize.trans a.size) (by rw [stride]; exact bSize.trans b.size)
      (by rw [aState]; exact a.arrayExtent) (by rw [entered_stack]; exact a.stackExtent)
      (by rw [aState, entered_stack]; exact a.arrayStack)
      (by rwa [aState, bState]) (by rwa [aStack, bStack])
    rw [equalBody]
  rw [← trace] at runB
  exact ⟨s,t,_,runA,runB,bound,first,second⟩

#print axioms reversal_result
#print axioms reversal_pair
end Crypto.KzgBitReversal.X86_64
