import Reference.KzgFrSubEthLib
import Proofs.KzgFrSub.X86Path
import Proofs.X25519Add.X86Rules
import Proofs.X25519Add.Borrow
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

namespace Crypto.Kzg.FrSub.X86_64

open X86 Crypto.Baseline
open Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt loaded Replay ScheduledExecution dataAccesses fetch_agrees local_memory_effect)
open Crypto.X86_64 (ReadsAgree)
open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Val) : Region := ⟨base, 100⟩
def stackRegion (s : Cpu) : Region := ⟨stackAddr s, 8⟩
def fieldRegion (base : Val) : Region := ⟨base, 32⟩
def constantRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86ModulusOffset, 32⟩
def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := ((codeRegion base).Contains p ∨ (stackRegion s).Contains p ∨ (constantRegion base).Contains p) ∨
    (((fieldRegion (inputAddr s)).Contains p ∨ (fieldRegion (rightAddr s)).Contains p) ∧ ¬(fieldRegion (resultAddr s)).Contains p)
  exclusive p := (fieldRegion (resultAddr s)).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  code : loaded x86Instructions base cpu
  live : cpu.ms = none
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  inputAligned : (inputAddr cpu).toNat % 8 = 0
  rightAligned : (rightAddr cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  constantExtent : (constantRegion base).Valid
  constantMatch : readLimbs cpu.mem (base + BitVec.ofNat 64 x86ModulusOffset) = modulusWords
  valid : (readLimbs cpu.mem (inputAddr cpu)).value < modulus
  rightValid : (readLimbs cpu.mem (rightAddr cpu)).value < modulus
  linkExtent : (stackRegion cpu).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  inputExtent : (fieldRegion (inputAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  separatesCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separatesConstant : (fieldRegion (resultAddr cpu)).Disjoint (constantRegion base)
  separatesLink : (fieldRegion (resultAddr cpu)).Disjoint (stackRegion cpu)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  constantAccess : ∀ p, (constantRegion base).Contains p → canonical p = true ∧ authority.readable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  inputAccess : ∀ p, (fieldRegion (inputAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  rightAccess : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → canonical p = true ∧ authority.writable p
  separatesInput : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (inputAddr cpu))
  separatesRight : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

private theorem Invocation.grants {base : Val} (c : Invocation base) : Grants base c.authority 0 c.cpu := by
  have size : byteLength x86Instructions = 100 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun _ i hi => c.inputAccess _ (caller_region_contains_offset _ c.inputExtent _ hi),
    fun _ i hi => c.rightAccess _ (caller_region_contains_offset _ c.rightExtent _ hi),
    fun i hi => c.constantAccess _ (caller_region_contains_offset _ c.constantExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private def borrowedAuthority {base : Val} (c : Invocation base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (callScope base c.cpu).protected p,
   fun p => c.authority.writable p ∧ (callScope base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ (callScope base c.cpu).protected p⟩

private theorem borrowed_scope {base : Val} (c : Invocation base) :
    ScopedAuthority (callScope base c.cpu) (borrowedAuthority c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

private theorem borrowed_grants {base : Val} (c : Invocation base) :
    Grants base (borrowedAuthority c) 0 c.cpu := by
  have g := c.grants
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have size : byteLength x86Instructions = 100 := by decide +kernel
    exact ⟨(g.code i hi).1, (g.code i hi).2,
      .inl (.inl (.inl (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi))))⟩
  · intro early i hi
    have held := caller_region_contains_offset (fieldRegion (inputAddr c.cpu)) c.inputExtent _ hi
    exact ⟨(g.readInput early i hi).1, (g.readInput early i hi).2,
      .inl (.inr ⟨.inl held, fun h => c.separatesInput _ ⟨h, held⟩⟩)⟩
  · intro early i hi
    have held := caller_region_contains_offset (fieldRegion (rightAddr c.cpu)) c.rightExtent _ hi
    exact ⟨(g.readRight early i hi).1, (g.readRight early i hi).2,
      .inl (.inr ⟨.inr held, fun h => c.separatesRight _ ⟨h, held⟩⟩)⟩
  · intro i hi
    exact ⟨(g.constants i hi).1, (g.constants i hi).2,
      .inl (.inl (.inr (.inr (caller_region_contains_offset _ c.constantExtent _ hi))))⟩
  · intro i hi
    exact ⟨(g.writes i hi).1, (g.writes i hi).2,
      caller_region_contains_offset _ c.resultExtent _ hi⟩
  · intro i hi
    exact ⟨(g.readLink i hi).1, (g.readLink i hi).2,
      .inl (.inl (.inr (.inl (caller_region_contains_offset _ c.linkExtent _ hi))))⟩

private theorem Invocation.linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    32 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - resultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat) (hi : i < 100) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  Or.inl (Or.inl (Or.inl (caller_region_contains_offset _ c.codeExtent _ hi)))

private theorem resultByteHeld {base : Val} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (callScope base c.cpu).protected
      (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

def left (s : Cpu) : Words := readLimbs s.mem (inputAddr s)
def right (s : Cpu) : Words := readLimbs s.mem (rightAddr s)
def answer (s : Cpu) : Words := subtractResidues (left s) (right s) modulusWords

def run (s : Cpu) := execute program s

private def SerialResult (s out : Cpu) : Prop :=
  byteView out.mem = writeLimbs (byteView s.mem) (resultAddr s) (answer s) ∧
    out.ms = none ∧ out.rip = s.mem.readSize .q (stackAddr s) ∧
    out.regs.get .rsp = stackAddr s + 8#64 ∧
    out.regs.get .rax = 0 ∧
    ∀ r ∉ .rsp :: clobbers, out.regs.get r = s.regs.get r

private theorem nativeEffect {base : Val} (c : Invocation base) : SerialResult c.cpu (run c.cpu) := by
  have pool : readLimbs c.cpu.mem (constantAddr c.cpu.rip) = modulusWords := by
    rw [c.pc]
    exact c.constantMatch
  exact serial_effect c.cpu c.live pool c.linkOutside c.returnCanonical

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = 0
  fieldValue : toLE 32 (readLimbs out.mem (resultAddr c.cpu)).value =
    toLE 32 (reference (toLE 32 (left c.cpu).value) (toLE 32 (right c.cpu).value))
  decoded : FrInverse.decode (toLE 32 (readLimbs out.mem (resultAddr c.cpu)).value) =
    FrInverse.decode (toLE 32 (left c.cpu).value) - FrInverse.decode (toLE 32 (right c.cpu).value)
  returns : out.rip = c.cpu.mem.readSize .q (stackAddr c.cpu)
  stack : out.regs.get .rsp = stackAddr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.read p = c.cpu.mem.read p

private theorem words_eq {a b : Words} (h0 : a.low = b.low) (h1 : a.midLow = b.midLow)
    (h2 : a.midHigh = b.midHigh) (h3 : a.high = b.high) : a = b := by
  cases a
  cases b
  simp_all

attribute [local irreducible] run

private theorem answer_reference {base : Val} (c : Invocation base) :
    toLE 32 (answer c.cpu).value =
      toLE 32 (reference (toLE 32 (left c.cpu).value) (toLE 32 (right c.cpu).value)) :=
  (residues_reference _ _ c.valid c.rightValid).trans (reference_bytes _ _ (by
    have fit : (readLimbs c.cpu.mem (rightAddr c.cpu)).value < 256 ^ 32 := (right c.cpu).value_lt
    rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt fit]
    exact c.rightValid))

attribute [local irreducible] answer

set_option maxRecDepth 8192 in
private theorem result_words {base : Val} (c : Invocation base) {initial actual : Mem} (words : Words)
    (kept : KeepsBorrowed (callScope base c.cpu) initial.read actual.read)
    (memory : byteView initial = writeLimbs (byteView c.cpu.mem) (resultAddr c.cpu) words) :
    readLimbs actual (resultAddr c.cpu) = words := by
  have word (i : Fin 4) : actual.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      wordAt words i.val := by
    have agree : actual.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        initial.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      Mem.readN_congr _ _ _ 8 (fun j hj => kept _ (resultByteHeld c i ⟨j, hj⟩))
    rw [agree, byteView_read64, memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  apply words_eq
  · simpa [readLimbs, wordAt, byteView_read64] using word 0
  · simpa [readLimbs, wordAt, byteView_read64] using word 1
  · simpa [readLimbs, wordAt, byteView_read64] using word 2
  · simpa [readLimbs, wordAt, byteView_read64] using word 3

set_option maxRecDepth 8192 in
private theorem result_outside {base : Val} (c : Invocation base) {initial actual : Mem} (words : Words)
    (kept : KeepsBorrowed (callScope base c.cpu) initial.read actual.read)
    (memory : byteView initial = writeLimbs (byteView c.cpu.mem) (resultAddr c.cpu) words)
    {p : Val} (held : (callScope base c.cpu).protected p) (outside : ¬(fieldRegion (resultAddr c.cpu)).Contains p) :
    actual.read p = c.cpu.mem.read p := by
  refine (kept p held).trans ?_
  have cell : (byteView initial).cells p = (byteView c.cpu.mem).cells p := by
    rw [memory, writeLimbs]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent p outside)
  simpa only [byteView_read] using read8_of_cell p cell

private theorem schedule_owned {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay bytes base authority s code events t)
    {scope : BorrowScope} (env : Environment scope) (owned : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledExecution bytes base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i tail events data live fetched form observed grants later ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have ownedHead := owned _ List.mem_cons_self
    have read : ReadsAgree data s.mem incoming := fun p h => before p (ownedHead.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := local_memory_effect s incoming i data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    obtain ⟨out, executed, preserved⟩ := ih (fun e h => owned e (List.mem_cons_of_mem _ h)) (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : dataAccesses current i = some data := by
      rw [← observed]
      unfold dataAccesses
      split <;> first | rfl | exact Crypto.X86_64.dataAccesses_replace i s m
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

set_option maxRecDepth 8192 in
private theorem liftResult {base : Val} (c : Invocation base) (env : c.Environment)
    {serialState : Cpu} {events : List Event} (effect : SerialResult c.cpu serialState)
    (replay : Replay x86Instructions base c.authority c.cpu program events serialState)
    (owned : ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) :
    ∃ out, ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧ Result c out := by
  have code (i : Nat) (hi : i < byteLength x86Instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have size : byteLength x86Instructions = 100 := by decide +kernel
    exact c.codeHeld i (by simpa [size] using hi)
  obtain ⟨mem, scheduled, kept⟩ := schedule_owned replay env owned code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  obtain ⟨memory, live, ret, stack, status, regs⟩ := effect
  have reads := result_words c (answer c.cpu) kept memory
  have frame : platformState serialState = platformState c.cpu :=
    Crypto.Kzg.FrSub.X86_64.Replay.keeps_platform replay
  have bytes := (congrArg (fun w : Words => toLE 32 w.value) reads).trans (answer_reference c)
  refine ⟨_, scheduled, ⟨status, bytes, decode_of_raw_result ?_ bytes, ret, stack, live, ?_, frame, ?_⟩⟩
  · have fit : (right c.cpu).value < 256 ^ 32 := (right c.cpu).value_lt
    rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt fit]
    exact c.rightValid
  · intro i
    exact regs _ (by revert i; decide +kernel)
  · exact fun p held outside => result_outside c (answer c.cpu) kept memory held outside

set_option maxRecDepth 8192 in
private theorem scheduledCall {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay x86Instructions base c.authority c.cpu program events (run c.cpu) ∧
      ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 26 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, machinePath⟩ := path c.pc c.code c.live c.grants c.executableReadOnly
  have replay : Replay x86Instructions base c.authority c.cpu program events (run c.cpu) := by simpa only [run] using machinePath
  obtain ⟨scopedEvents, scopedPath⟩ := path c.pc c.code c.live (borrowed_grants c)
    (fun p exec write => c.executableReadOnly p exec.1 write.1)
  have owned : ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
    rw [public_trace replay scopedPath (⟨rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩ : SameAddress c.cpu c.cpu 0) c.pc]
    exact scopedPath.borrowed_accesses (borrowed_scope c)
  obtain ⟨out, schedule, result⟩ := liftResult c env (nativeEffect c) replay owned
  refine ⟨out, events, replay, schedule, ?_, result, owned⟩
  rw [replay.event_count]
  decide +kernel

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => callScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 26
  scheduled := fun {base} c env events out => ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution x86Instructions base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := SameAddress a.cpu b.cpu 0

namespace kzg_fr_sub

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledCall call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledCall a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledCall b envB
    have trace := public_trace runA runB same a.pc
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end kzg_fr_sub
end Crypto.Kzg.FrSub.X86_64
