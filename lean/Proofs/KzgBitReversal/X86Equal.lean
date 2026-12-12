import Proofs.KzgBitReversal.X86Entry
import Proofs.KzgBitReversal.X86Platform
import Proofs.KzgBitReversal.EthLib
import Proofs.BorrowedState
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority authorized_event)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (Event ReportedAccess platformState)

def codeRegion (base : Val) : Region := ⟨base, 152⟩
def scratchRegion (s : Cpu) : Region := ⟨(stackRegion s).base, 56⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def inputRegion (p : Val) : Region := ⟨p, 8⟩

def callScope (base : Val) (bits stride : Nat) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (linkRegion s).Contains p ∨
    (inputRegion (s.regs.get .rsi)).Contains p ∨ (inputRegion (s.regs.get .rdx)).Contains p
  exclusive p := (arena (s.regs.get .rdi) bits stride).Contains p ∨ (scratchRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  bits : Nat
  stride : Nat
  bitsPositive : 0 < bits
  bitsFit : bits < 64
  strideFit : stride < 2 ^ 64
  multiple : stride % 16 = 0
  length : cpu.mem.readSize .q (cpu.regs.get .rsi) = BitVec.ofNat 64 (2 ^ bits)
  size : cpu.mem.readSize .q (cpu.regs.get .rdx) = BitVec.ofNat 64 stride
  arrayAligned : stride ≠ 0 → (cpu.regs.get .rdi).toNat % 8 = 0
  pc : cpu.rip = base
  live : cpu.ms = none
  loaded : loaded x86Instructions base cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  codeExtent : (codeRegion base).Valid
  stackExtent : (stackRegion cpu).Valid
  arrayExtent : (arena (cpu.regs.get .rdi) bits stride).Valid
  arrayStack : (arena (cpu.regs.get .rdi) bits stride).Disjoint (stackRegion cpu)
  arrayCode : (arena (cpu.regs.get .rdi) bits stride).Disjoint (codeRegion base)
  stackCode : (stackRegion cpu).Disjoint (codeRegion base)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  readStack : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  writeScratch : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  arrayAccess : ∀ p, (arena (cpu.regs.get .rdi) bits stride).Contains p →
    canonical p = true ∧ authority.readable p ∧ authority.writable p
  inputsValid : ∀ r ∈ [GPR.rsi, GPR.rdx], (inputRegion (cpu.regs.get r)).Valid
  inputsAligned : ∀ r ∈ [GPR.rsi, GPR.rdx], (cpu.regs.get r).toNat % 8 = 0
  inputsRead : ∀ r ∈ [GPR.rsi, GPR.rdx], ∀ p, (inputRegion (cpu.regs.get r)).Contains p →
    canonical p = true ∧ authority.readable p
  inputsArray : ∀ r ∈ [GPR.rsi, GPR.rdx],
    (arena (cpu.regs.get .rdi) bits stride).Disjoint (inputRegion (cpu.regs.get r))
  inputsStack : ∀ r ∈ [GPR.rsi, GPR.rdx],
    (stackRegion cpu).Disjoint (inputRegion (cpu.regs.get r))

def Invocation.Environment {base : Val} (c : Invocation base) :=
  Crypto.X86_64.Environment (callScope base c.bits c.stride c.cpu)

theorem image_length : byteLength x86Instructions = 152 := by decide +kernel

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

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  values : Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.regs.get .rdi) out.mem.read) =
    EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
      (Array.ofFn (entries (bits := c.bits) (stride := c.stride) (c.cpu.regs.get .rdi) c.cpu.mem.read))
  abi : Restored c.cpu out
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.bits c.stride c.cpu).protected p →
    ¬(callScope base c.bits c.stride c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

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

def callCode (bits stride : Nat) : List Instr := prepareInputs ++ invocationCode bits stride

def stepBound (bits stride : Nat) : Nat :=
  25 + 2 ^ bits * (17 + 8 * bits + 8 * (stride / 8))

private theorem reverse_length (n : Nat) : (reverseCode n).length = 8 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reverseCode, List.length_append, ih]
    change 8 + (8 * n + 2) = 8 * (n + 1) + 2
    omega

private theorem exchange_length (n : Nat) : (exchangeCode n).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exchangeCode, List.length_append, ih]
    change 8 + 8 * n = 8 * (n + 1)
    omega

private theorem scan_length (bits stride n i : Nat) :
    (scanCode bits stride n i).length ≤ n * (17 + 8 * bits + 8 * (stride / 8)) := by
  induction n generalizing i with
  | zero => simp [scanCode]
  | succ n ih =>
    rw [scanCode]
    split
    · have later := ih (i + 1)
      simp only [List.length_append, visitCode, reverse_length,
        show setupReverse.length = 3 from rfl, show paired.length = 2 from rfl,
        show advance.length = 3 from rfl]
      split
      · simp only [List.length_append, exchange_length]
        rw [show addresses.length = 7 from rfl, Nat.succ_mul n]
        omega
      · simp only [List.length_nil]
        rw [Nat.succ_mul n]
        omega
    · simp

theorem call_bound (bits stride : Nat) : (callCode bits stride).length ≤ stepBound bits stride := by
  simp only [callCode, invocationCode, List.length_append, stepBound]
  split
  · change 2 + (9 + 0 + 9) ≤ _
    omega
  · simp only [List.length_append]
    have bound := scan_length bits stride (2 ^ bits) 0
    change 2 + (9 + (5 + _) + 9) ≤ _
    omega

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
theorem run_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ serial out events, Replay x86Instructions base c.authority c.cpu (callCode c.bits c.stride) events serial ∧
      ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ stepBound c.bits c.stride ∧ Result c out ∧
      ∀ e ∈ events, CallAccess c.borrow (ReportedAccess e.1 e.2.1 e.2.2) := by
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
  have protectedCode (j : Nat) (inside : j < byteLength x86Instructions) :
      c.borrow.protected (base + BitVec.ofNat 64 j) :=
    Or.inl (Or.inl (c.codeAt j (by simpa only [image_length] using inside)))
  let replay := enterPath.append scan
  have ownership := replay.borrowed_accesses c.scoped
  let physical := replay.ambient (outer := c.authority) ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  obtain ⟨mem, scheduled, kept⟩ := physical.scheduled env ownership protectedCode 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  refine ⟨_, { execute (invocationCode c.bits c.stride) start with mem := mem }, first ++ body, physical, scheduled, ?_,
    ?_, ownership⟩
  · exact physical.event_count.le.trans (call_bound _ _)
  · refine Result.mk ?_ ?_ ?_ ?_
    · have serialValues := effect.values
      rw [state] at serialValues
      have output : entries (bits := c.bits) (stride := c.stride) (c.cpu.regs.get .rdi) mem.read =
          entries (c.cpu.regs.get .rdi) (execute (invocationCode c.bits c.stride) start).mem.read := by
        funext i j
        exact kept _ (Or.inr (Or.inl (address_in_arena c.arrayExtent i j)))
      rw [output, serialValues]
      exact reference_eq_ethlib _
    · refine ⟨effect.abi.status, ?_, ?_, effect.abi.live, ?_⟩
      · rw [effect.abi.link, stack]; rfl
      · rw [effect.abi.stack, stack]
      · intro i
        exact (effect.abi.saved i).trans (entered_saved c.cpu i)
    · exact replay.keeps_platform
    · intro p held outside
      exact (kept p held).trans (replay.borrow_frame c.scoped p outside)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => callScope base c.bits c.stride c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound c := stepBound c.bits c.stride
  scheduled := fun {base} c env events out => ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := a.bits = b.bits ∧ a.stride = b.stride ∧ a.cpu.regs.get .rdi = b.cpu.regs.get .rdi ∧
    a.cpu.regs.get .rsp = b.cpu.regs.get .rsp ∧
    a.cpu.regs.get .rsi = b.cpu.regs.get .rsi ∧ a.cpu.regs.get .rdx = b.cpu.regs.get .rdx ∧
    a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

namespace kzg_bit_reversal

def requirements : BorrowedState.Requirements :=
  ⟨specification, fun out => out.regs.get .rax, fun _ => 0⟩

set_option maxRecDepth 8192 in
private theorem nativeEqual : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨_, out, events, _, native, bound, result, access⟩ := run_call call env
    exact ⟨out, events, native, bound, result, fun e eligible a recorded =>
      (List.mem_singleton.mp recorded).symm ▸ access e eligible⟩
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, runA, scheduledA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, runB, scheduledB, _, _, _⟩ := run_call b envB
    have trace : eventsA = eventsB := by
      rcases same with ⟨bits, stride, array, stack, n, size, _⟩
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
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩

theorem equal : BorrowedState.Equal requirements := ⟨nativeEqual, fun _ _ result => result.abi.status⟩

#print axioms equal
end kzg_bit_reversal
end Crypto.KzgBitReversal.X86_64
