import Proofs.SHA512.X86Replay
import Proofs.SHA512.InitIV
import Proofs.HMACSHA256.RegionSlice
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

namespace Crypto.SHA512.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess DataByte)
open Crypto.Poly1305.X86_64 (LeafGrants LeafImage loaded Replay ScheduledExecution)

def stateRegion (s : Cpu) : Region := ⟨buffer s, 200⟩
def writtenRegion (s : Cpu) : Region := regionSlice (stateRegion s) 0 72
def imageRegion (base : Val) : Region := ⟨base, 83⟩
def ivRegion (s : Cpu) : Region := ⟨pool s, 64⟩
def linkRegion (s : Cpu) : Region := ⟨linkPtr s, 8⟩

def initScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (imageRegion base).Contains p ∨ (ivRegion s).Contains p ∨ (linkRegion s).Contains p ∨
    ((stateRegion s).Contains p ∧ ¬(writtenRegion s).Contains p)
  exclusive p := (writtenRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  code : loaded X86Code base cpu
  live : cpu.ms = none
  stackAligned : (linkPtr cpu).toNat % 16 = 8
  stateAligned : (buffer cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (linkPtr cpu)) = true
  stateExtent : (stateRegion cpu).Valid
  codeExtent : (imageRegion base).Valid
  ivExtent : (ivRegion cpu).Valid
  linkExtent : (linkRegion cpu).Valid
  stateImage : (stateRegion cpu).Disjoint (imageRegion base)
  stateIV : (stateRegion cpu).Disjoint (ivRegion cpu)
  stateLink : (stateRegion cpu).Disjoint (linkRegion cpu)
  codeAccess : ∀ p, (imageRegion base).Contains p → canonical p = true ∧ authority.executable p
  ivAccess : ∀ p, (ivRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  linkAccess : ∀ p, (linkRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (writtenRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  ivBytes : ∀ i : Fin 64, cpu.mem.read (pool cpu + BitVec.ofNat 64 i.val) = X86IV[i.val]!.toBitVec

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (initScope base c.cpu)

@[simp] private theorem written_base (s : Cpu) : (writtenRegion s).base = buffer s := by
  simp [writtenRegion, regionSlice, stateRegion]

private theorem Invocation.writtenExtent {base : Val} (c : Invocation base) : (writtenRegion c.cpu).Valid :=
  regionSlice_valid _ _ _ c.stateExtent (by change 0 + 72 ≤ 200; decide)

private theorem Invocation.inside {base : Val} (c : Invocation base) (p : Val)
    (h : (writtenRegion c.cpu).Contains p) : (stateRegion c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.stateExtent (by change 0 + 72 ≤ 200; decide) p h

private theorem Invocation.operands {base : Val} (c : Invocation base) : Operands c.cpu := by
  refine ⟨c.live, c.returnCanonical, ?_, ?_⟩
  · intro i hi j
    let addr := pool c.cpu + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
    have iv : (ivRegion c.cpu).Contains addr := by
      unfold addr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.ivExtent _ (by change 8 * i + j.val < 64; have := j.isLt; omega)
    have away := caller_outside_delta _ c.writtenExtent addr (fun hit => c.stateIV addr ⟨c.inside addr hit, iv⟩)
    simpa only [written_base, addr] using away
  · intro j
    have link := caller_region_contains_offset _ c.linkExtent j.val j.isLt
    simpa only [written_base] using caller_outside_delta _ c.writtenExtent _
      (fun hit => c.stateLink _ ⟨c.inside _ hit, link⟩)

private theorem Invocation.grants {base : Val} (c : Invocation base) :
    LeafGrants leaf base c.authority (leafEntry c.cpu) := by
  unfold leafEntry
  rw [begin_effect c.cpu c.live]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact c.codeAccess _ (caller_region_contains_offset _ c.codeExtent i (by
      have length : Crypto.Keccak256.byteLength leaf.bytes = 83 := by decide +kernel
      rwa [length] at hi))
  · intro i hi
    let ptr := (c.cpu.regs.set .rsi (pool c.cpu)).get .rsi + BitVec.ofNat 64 i
    change canonical ptr = true ∧ c.authority.readable ptr
    have addr : ptr = pool c.cpu + BitVec.ofNat 64 i := by simp [ptr, Regs.get_set_same]
    rw [addr]
    exact c.ivAccess _ (caller_region_contains_offset _ c.ivExtent i hi)
  · intro i hi
    have baseAddr : leaf.target {c.cpu with regs := c.cpu.regs.set .rsi (pool c.cpu), rip := c.cpu.rip + 7#64} = buffer c.cpu := by
      change (c.cpu.regs.set .rsi (pool c.cpu)).get .rdi = c.cpu.regs.get .rdi
      exact Regs.get_set_ne _ _ _ _ (by decide)
    rw [baseAddr]
    have within := caller_region_contains_offset _ c.writtenExtent i hi
    rw [written_base] at within
    exact c.writable _ within
  · intro i hi
    have baseAddr : Crypto.Poly1305.X86_64.linkPtr {c.cpu with regs := c.cpu.regs.set .rsi (pool c.cpu), rip := c.cpu.rip + 7#64} =
        linkPtr c.cpu := by
      change (c.cpu.regs.set .rsi (pool c.cpu)).get .rsp = c.cpu.regs.get .rsp
      exact Regs.get_set_ne _ _ _ _ (by decide)
    rw [baseAddr]
    exact c.linkAccess _ (caller_region_contains_offset _ c.linkExtent i hi)

private def borrowedAuthority {base : Val} (c : Invocation base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ ((ivRegion c.cpu).Contains p ∨ (linkRegion c.cpu).Contains p),
   fun p => c.authority.writable p ∧ (initScope base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ (imageRegion base).Contains p⟩

private theorem borrowed_scope {base : Val} (c : Invocation base) :
    ScopedAuthority (initScope base c.cpu) (borrowedAuthority c) :=
  ⟨fun _ h => .inl (.inr (h.2.elim Or.inl (fun link => .inr (.inl link)))),
    fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat)
    (inside : i < Crypto.Keccak256.byteLength X86Code) :
    (imageRegion base).Contains (base + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ c.codeExtent _ (by
    have length : Crypto.Keccak256.byteLength X86Code = 83 := by decide +kernel
    rwa [length] at inside)

private theorem borrowed_wx {base : Val} (c : Invocation base) :
    ∀ p, (borrowedAuthority c).executable p → ¬(borrowedAuthority c).writable p :=
  fun p code write => c.stateImage p ⟨c.inside p write.2, code.2⟩

private theorem ambient_grants {base : Val} (c : Invocation base) {s : Cpu} {op : Instr} {data}
    (grants : PermittedAccesses (borrowedAuthority c) s op data) :
    PermittedAccesses c.authority s op data := by
  refine ⟨fun p hit => ⟨(grants.1 p hit).1, (grants.1 p hit).2.1⟩, ?_⟩
  intro a member p hit
  have access := grants.2 a member p hit
  refine ⟨access.1, ?_⟩
  cases h : a.write <;> simpa [h] using (show _ ∧ _ from by simpa [h, borrowedAuthority] using access.2).1

private theorem ambient_schedule {base : Val} (c : Invocation base) {s out : Cpu}
    {env : c.Environment} {tick : Nat} {events}
    (view : ScheduledExecution X86Code base (borrowedAuthority c) env tick s events out) :
    ScheduledExecution X86Code base c.authority env tick s events out := by
  induction view with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (ambient_grants c grants) ih

private theorem borrowed_grants {base : Val} (c : Invocation base) :
    LeafGrants leaf base (borrowedAuthority c) (leafEntry c.cpu) := by
  have g := c.grants
  have start : leafEntry c.cpu = {c.cpu with
      regs := c.cpu.regs.set .rsi (pool c.cpu), rip := c.cpu.rip + 7#64} :=
    begin_effect c.cpu c.live
  have source : leaf.source (leafEntry c.cpu) = pool c.cpu := by
    rw [start]
    change (c.cpu.regs.set .rsi (pool c.cpu)).get .rsi = pool c.cpu
    exact Regs.get_set_same _ _ _
  have target : leaf.target (leafEntry c.cpu) = buffer c.cpu := by
    rw [start]
    change (c.cpu.regs.set .rsi (pool c.cpu)).get .rdi = c.cpu.regs.get .rdi
    exact Regs.get_set_ne _ _ _ _ (by decide)
  have link : Crypto.Poly1305.X86_64.linkPtr (leafEntry c.cpu) = linkPtr c.cpu := by
    rw [start]
    change (c.cpu.regs.set .rsi (pool c.cpu)).get .rsp = c.cpu.regs.get .rsp
    exact Regs.get_set_ne _ _ _ _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨(g.code i hi).1, (g.code i hi).2, c.codeHeld i hi⟩
  · intro i hi
    refine ⟨(g.readsSource i hi).1, (g.readsSource i hi).2, ?_⟩
    rw [source]
    exact .inl (caller_region_contains_offset _ c.ivExtent i hi)
  · intro i hi
    refine ⟨(g.writesTarget i hi).1, (g.writesTarget i hi).2, ?_⟩
    rw [target, ← written_base]
    exact caller_region_contains_offset _ c.writtenExtent i hi
  · intro i hi
    refine ⟨(g.readsLink i hi).1, (g.readsLink i hi).2, ?_⟩
    rw [link]
    exact .inr (caller_region_contains_offset _ c.linkExtent i hi)

private theorem Invocation.readReference {base : Val} (c : Invocation base) (i : Fin 8) :
    readIV c.cpu i.val = derivedIV i := by
  exact read_iv _ _ (fun j => by
    rw [byteView_read, c.ivBytes, target_iv_bytes.1]) i

structure InitResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  words : ∀ i : Fin 8, out.mem.readSize .q (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) = (EthLib.Cryptography.Hash.Sha512.IV.get i).toBitVec
  count : out.mem.readSize .q (buffer c.cpu + 64#64) = 0#64
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (linkPtr c.cpu)
  stack : out.regs.get .rsp = linkPtr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (initScope base c.cpu).protected p → ¬(writtenRegion c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

private theorem stateWordHeld {base : Val} (c : Invocation base) (i : Fin 9) (j : Fin 8) :
    (initScope base c.cpu).protected (buffer c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← written_base]
  exact caller_region_contains_offset _ c.writtenExtent _ (by change 8 * i.val + j.val < 72; have := i.isLt; have := j.isLt; omega)

def NoStateReads {base : Val} (c : Invocation base) (events : List Event) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e.2.2, a.write = false →
    ∀ p, DataByte a p → ¬(stateRegion c.cpu).Contains p

private theorem no_state_reads {base : Val} (c : Invocation base) {s out : Cpu} {ops events}
    (view : Replay X86Code base (borrowedAuthority c) s ops events out) : NoStateReads c events := by
  induction view with
  | nil => simp [NoStateReads]
  | step _ _ _ _ grants _ ih =>
    intro e member a present read p byte hit
    rcases List.mem_cons.mp member with rfl | later
    · have allowed := (grants.2 a present p byte).2
      simp only [read, Bool.false_eq_true, if_false] at allowed
      exact allowed.2.elim (fun iv => c.stateIV p ⟨hit, iv⟩) (fun link => c.stateLink p ⟨hit, link⟩)
    · exact ih e later a present read p byte hit

attribute [local irreducible] x86Run

set_option maxRecDepth 8192 in
private theorem scheduledInit {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay X86Code base (borrowedAuthority c) c.cpu x86Ops events (x86Run c.cpu) ∧
      ScheduledExecution X86Code base c.authority env 0 c.cpu events out ∧
      events.length ≤ 20 ∧ InitResult c out ∧
      (∀ e ∈ events, CallAccess (initScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      NoStateReads c events := by
  obtain ⟨events, replay⟩ := path c.pc c.live c.code (borrowed_grants c) (borrowed_wx c)
  have allowed := replay.borrowed_accesses (borrowed_scope c)
  have effect := x86_effect c.cpu c.operands
  dsimp only at effect
  generalize x86Run c.cpu = serial at replay effect ⊢
  have code (i : Nat) (inside : i < Crypto.Keccak256.byteLength X86Code) :
      (initScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : Crypto.Keccak256.byteLength X86Code = 83 := by decide +kernel
    exact .inl (.inl (caller_region_contains_offset _ c.codeExtent i (by rw [length] at inside; exact inside)))
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled env (borrowed_scope c) code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  obtain ⟨memory, status, returns, stack, live, regs, platform⟩ := effect
  have word (i : Fin 9) : mem.readSize .q (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) = outputWord c.cpu i.val := by
    have agree : mem.readSize .q (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serial.mem.readSize .q (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact kept _ (stateWordHeld c i ⟨j, hj⟩)
    rw [agree, byteView_read64, memory, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  refine ⟨_, events, replay, ambient_schedule c scheduled, by rw [replay.event_count]; decide +kernel,
    ⟨?_, word 8, status, returns, stack, live, ?_, platform, ?_⟩, allowed, no_state_reads c replay⟩
  · intro i
    exact (word ⟨i.val, by have := i.isLt; omega⟩).trans (by
      simp only [outputWord, if_pos i.isLt]
      exact (c.readReference i).trans (Crypto.Reference.sha512InitialWord_eq_ethlib i))
  · intro i
    exact regs _ (by revert i; decide +kernel) (by revert i; decide +kernel)
  · intro p held outside
    refine (kept p held).trans ?_
    have difference : 72 ≤ (p - buffer c.cpu).toNat := by
      simpa only [written_base] using caller_outside_delta _ c.writtenExtent p outside
    have cell : (byteView serial.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory]
      exact writeWords_outside _ _ _ _ _ difference
    simpa only [byteView_read] using read8_of_cell p cell

/-- A linked caller can reuse the serial Init path without changing its CPU state or grants. -/
theorem Invocation.serialPath {base : Val} (c : Invocation base)
    (wx : ∀ p, c.authority.executable p → ¬c.authority.writable p) :
    ∃ events, Replay X86Code base c.authority c.cpu x86Ops events (x86Run c.cpu) :=
  path c.pc c.live c.code c.grants wx

set_option maxRecDepth 8192 in
theorem Invocation.serialResult {base : Val} (c : Invocation base) :
    InitResult c (x86Run c.cpu) ∧
      (∀ p, ¬(writtenRegion c.cpu).Contains p → (x86Run c.cpu).mem.read p = c.cpu.mem.read p) := by
  obtain ⟨memory, status, returns, stack, live, regs, platform⟩ := x86_effect c.cpu c.operands
  have word (i : Fin 9) : (x86Run c.cpu).mem.readSize .q (buffer c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      outputWord c.cpu i.val := by
    rw [byteView_read64, memory, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have outside (p : Val) (h : ¬(writtenRegion c.cpu).Contains p) :
      (x86Run c.cpu).mem.read p = c.cpu.mem.read p := by
    have difference : 72 ≤ (p - buffer c.cpu).toNat := by
      simpa only [written_base] using caller_outside_delta _ c.writtenExtent p h
    have cell : (byteView (x86Run c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory]
      exact writeWords_outside _ _ _ _ _ difference
    simpa only [byteView_read] using read8_of_cell p cell
  refine ⟨⟨?_, word 8, status, returns, stack, live, ?_, platform, fun p _ => outside p⟩, outside⟩
  · intro i
    exact (word ⟨i.val, by have := i.isLt; omega⟩).trans (by
      simp only [outputWord, if_pos i.isLt]
      exact (c.readReference i).trans (Crypto.Reference.sha512InitialWord_eq_ethlib i))
  · intro i
    exact regs _ (by revert i; decide +kernel) (by revert i; decide +kernel)


def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => initScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := InitResult
  stepBound := fun _ => 20
  scheduled := fun {base} c env events out =>
    ScheduledExecution X86Code base c.authority env 0 c.cpu events out ∧ NoStateReads c events
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution X86Code base c.authority env 0 c.cpu events out ∧ NoStateReads c events ∧ cost = events.length
  samePublic a b := a.cpu.rip = b.cpu.rip ∧ buffer a.cpu = buffer b.cpu ∧ linkPtr a.cpu = linkPtr b.cpu ∧
    a.cpu.mem.readSize .q (linkPtr a.cpu) = b.cpu.mem.readSize .q (linkPtr b.cpu)

namespace sha512_init

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed, noRead⟩ := scheduledInit call env
    exact ⟨out, events, ⟨native, noRead⟩, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _, noReadA⟩ := scheduledInit a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _, noReadB⟩ := scheduledInit b envB
    rw [← trace runA runB same.1 same.2.1 same.2.2.1] at scheduledB noReadB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, noReadA, rfl⟩, ⟨scheduledB, noReadB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact ⟨h.1, h.2.1⟩

#print axioms equal
end sha512_init
end Crypto.SHA512.X86_64
