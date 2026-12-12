import Proofs.Ed25519ScalarAdd.X86Call
import Reference.ModularAdd
import Reference.Ed25519ScalarAdd
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.PlatformFrame

import Proofs.Ed25519FeMul.X86AmbientSchedule
import Proofs.BlsFp6Mul.X86Authority

namespace Crypto.Ed25519.ScalarAdd.X86_64.Standard

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64
open Crypto.Ed25519.ScalarAdd.X86_64
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.AES128CTR.X86_64 (PublicRegisters)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event Environment ReportedAccess byteView byteView_read byteView_read64 platformState scalar_platform_frame)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted)
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, 32⟩
def leftRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def modulusRegion (size : Nat) (s : Cpu) : Region := ⟨s.regs.get .rdx, size⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def codeRegion (bytes : List (Array UInt8)) (base : Val) : Region := ⟨base, byteLength bytes⟩

def scopeAt (bytes : List (Array UInt8)) (size : Nat) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion bytes base).Contains p ∨ (linkRegion s).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion size s).Contains p
  exclusive p := (resultRegion s).Contains p

structure Readable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  access : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

structure Invocation (bytes : List (Array UInt8)) (size : Nat) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  image : loaded bytes base cpu
  live : cpu.ms = none
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  leftAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  rightAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  modulusAligned : (cpu.regs.get .rdx).toNat % 8 = 0
  resultAligned : (cpu.regs.get .rcx).toNat % 8 = 0
  codeExtent : (codeRegion bytes base).Valid
  resultExtent : (resultRegion cpu).Valid
  resultLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  resultRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  resultCode : (resultRegion cpu).Disjoint (codeRegion bytes base)
  resultModulus : (resultRegion cpu).Disjoint (modulusRegion size cpu)
  resultLink : (resultRegion cpu).Disjoint (linkRegion cpu)
  modulusLength : 32 ≤ size
  left : Readable (leftRegion cpu) authority
  right : Readable (rightRegion cpu) authority
  modulus : Readable (modulusRegion size cpu) authority
  link : Readable (linkRegion cpu) authority
  outputRead : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  outputWrite : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  codeAccess : ∀ p, (codeRegion bytes base).Contains p → canonical p = true ∧ authority.executable p
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  leftBound : (readLimbs cpu.mem (cpu.regs.get .rdi)).value < (readLimbs cpu.mem (cpu.regs.get .rdx)).value
  rightBound : (readLimbs cpu.mem (cpu.regs.get .rsi)).value < (readLimbs cpu.mem (cpu.regs.get .rdx)).value

def Invocation.Environment {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) :=
  Crypto.X86_64.Environment (scopeAt bytes size base c.cpu)

private theorem window_granted {r : Region} {a : Authority} (write : Bool)
    (valid : r.Valid) (access : ∀ p, r.Contains p → canonical p = true ∧ (if write then a.writable p else a.readable p))
    (off : Nat) (fits : off + 8 ≤ r.bytes) : DataPermitted a ⟨write, r.base + BitVec.ofNat 64 off, 8⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access _ (caller_region_contains_offset _ valid _ (by change j < 8 at inside; omega))

theorem Invocation.windows {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) : Windows c.authority c.cpu where
  output := fun off fit => window_granted true c.resultExtent c.outputWrite off fit
  readOutput := fun off fit => window_granted false c.resultExtent c.outputRead off fit
  left := fun off fit => window_granted false c.left.extent c.left.access off fit
  right := fun off fit => window_granted false c.right.extent c.right.access off fit
  modulus := fun off fit => window_granted false c.modulus.extent c.modulus.access off (Nat.le_trans fit c.modulusLength)
  stack := fun off fit => window_granted false c.link.extent c.link.access off fit

private theorem resultByteHeld {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) (i : Fin 4) (j : Fin 8) :
    (scopeAt bytes size base c.cpu).protected (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.resultExtent
  change 8 * i.val + j.val < 32
  have := i.isLt
  have := j.isLt
  omega

def encodeLimbs (w : Words) : NumberBytes := toLE 32 w.value

theorem encoded_value (w : Words) : ofLE (encodeLimbs w) = w.value := by
  rw [encodeLimbs, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

structure Result {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) (expected : NumberBytes) (out : Cpu) : Prop where
  outputBytes : encodeLimbs (readLimbs out.mem (c.cpu.regs.get .rcx)) = expected
  returnCode : out.regs.get .rax = 0
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  regs : ∀ r ∉ .rsp :: coreClobbered, out.regs.get r = c.cpu.regs.get r
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt bytes size base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

theorem Invocation.outside {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base)
    (r : Region) (valid : r.Valid) (sep : (resultRegion c.cpu).Disjoint r) (j : Nat) (inside : j < r.bytes) :
    32 ≤ (r.base + BitVec.ofNat 64 j - c.cpu.regs.get .rcx).toNat := by
  exact caller_outside_delta _ c.resultExtent _ (fun hit => sep _ ⟨hit, caller_region_contains_offset _ valid _ inside⟩)

set_option maxHeartbeats 6000000 in
private theorem result_from_memory {bytes : List (Array UInt8)} {size : Nat} {base : Val} {authority : Authority} (c : Invocation bytes size base)
    (final : Cpu) {ops : List Instr} {events : List Event} (replay : Replay bytes base authority c.cpu ops events final)
    (mem : Mem) (kept : KeepsBorrowed (scopeAt bytes size base c.cpu) final.mem.read mem.read)
    (first answer : Words) (expected : NumberBytes) (reference : encodeLimbs answer = expected)
    (memory : byteView final.mem = writeLimbs (writeLimbs (byteView c.cpu.mem) (c.cpu.regs.get .rcx) first)
      (c.cpu.regs.get .rcx) answer)
    (live : final.ms = none) (status : final.regs.get .rax = 0) (ret : final.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp))
    (stack : final.regs.get .rsp = c.cpu.regs.get .rsp + 8#64)
    (regs : ∀ r ∉ .rsp :: coreClobbered, final.regs.get r = c.cpu.regs.get r) :
    Result c expected {final with mem := mem} := by
  have word (i : Fin 4) : mem.readSize .q (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    have agree : mem.readSize .q (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) =
        final.mem.readSize .q (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) :=
      Mem.readN_congr _ _ _ 8 (fun j hj => kept _ (resultByteHeld c i ⟨j, hj⟩))
    rw [agree, byteView_read64, memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have result : readLimbs mem (c.cpu.regs.get .rcx) = answer := by
    have a := word 0
    have b := word 1
    have d := word 2
    have e := word 3
    generalize answer = output at a b d e ⊢
    cases output
    simp [readLimbs, wordAt, byteView_read64] at a b d e ⊢
    exact ⟨a, b, d, e⟩
  have platform : platformState final = platformState c.cpu := Crypto.Ed25519.ScalarAdd.X86_64.Replay.platform_frame replay
  refine ⟨(congrArg encodeLimbs result).trans reference, status, ret, stack, live, regs, platform, ?_⟩
  · intro p owned outside
    refine (kept p owned).trans ?_
    have h : 32 ≤ (p - c.cpu.regs.get .rcx).toNat := caller_outside_delta _ c.resultExtent p outside
    have cell : (byteView final.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory]
      simp only [writeLimbs]
      have bound : 8 * 4 ≤ (p - c.cpu.regs.get .rcx).toNat := h
      rw [writeWords_outside _ _ _ _ _ bound, writeWords_outside _ _ _ _ _ bound]
    simpa only [byteView_read] using read8_of_cell p cell

set_option maxHeartbeats 6000000 in
theorem result_from_replay {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) (env : c.Environment)
    (final : Cpu) {ops : List Instr} {events : List Event} (replay : Replay bytes base c.authority c.cpu ops events final)
    (owned : ∀ e ∈ events, CallAccess (scopeAt bytes size base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2))
    (first answer : Words) (expected : NumberBytes) (reference : encodeLimbs answer = expected)
    (memory : byteView final.mem = writeLimbs (writeLimbs (byteView c.cpu.mem) (c.cpu.regs.get .rcx) first)
      (c.cpu.regs.get .rcx) answer)
    (live : final.ms = none) (status : final.regs.get .rax = 0) (ret : final.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp))
    (stack : final.regs.get .rsp = c.cpu.regs.get .rsp + 8#64)
    (regs : ∀ r ∉ .rsp :: coreClobbered, final.regs.get r = c.cpu.regs.get r) :
    ∃ out, ScheduledExecution bytes base c.authority env 0 c.cpu events out ∧ Result c expected out := by
  have image (i : Nat) (hi : i < byteLength bytes) :
      (scopeAt bytes size base c.cpu).protected (base + BitVec.ofNat 64 i) :=
    .inl (.inl (caller_region_contains_offset _ c.codeExtent i hi))
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled_owned env owned image 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  exact ⟨_, scheduled, result_from_memory c final replay mem kept first answer expected reference memory
    live status ret stack regs⟩

noncomputable def clipped {size : Nat} {base : Val} (c : Invocation instructions size base) :
    Crypto.Ed25519.ScalarAdd.X86_64.Invocation instructions size base := by
  let sc := scopeAt instructions size base c.cpu
  let grants : Authority := ⟨fun p => c.authority.readable p ∧ sc.protected p,
    fun p => c.authority.writable p ∧ sc.exclusive p,
    fun p => c.authority.executable p ∧ (codeRegion instructions base).Contains p⟩
  refine { cpu := c.cpu, authority := grants, pc := c.pc, image := c.image, live := c.live
           stackAligned := c.stackAligned, leftAligned := c.leftAligned, rightAligned := c.rightAligned
           modulusAligned := c.modulusAligned, resultAligned := c.resultAligned
           codeExtent := c.codeExtent, resultExtent := c.resultExtent
           resultLeft := c.resultLeft, resultRight := c.resultRight, resultCode := c.resultCode
           resultModulus := c.resultModulus, resultLink := c.resultLink
           modulusLength := c.modulusLength, returnCanonical := c.returnCanonical
           leftBound := c.leftBound, rightBound := c.rightBound
           permissions := ⟨fun p h => h.2, fun p h => h.2, fun p h => Or.inl (Or.inl h.2)⟩
           left := ?_, right := ?_, modulus := ?_, link := ?_, outputRead := ?_, outputWrite := ?_,
           codeAccess := ?_, exeReadOnly := ?_ }
  · refine ⟨c.left.extent, ?_⟩
    intro p hp; exact ⟨(c.left.access p hp).1, (c.left.access p hp).2, Or.inl (Or.inr (Or.inr (Or.inl hp)))⟩
  · refine ⟨c.right.extent, ?_⟩
    intro p hp; exact ⟨(c.right.access p hp).1, (c.right.access p hp).2, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))⟩
  · refine ⟨c.modulus.extent, ?_⟩
    intro p hp; exact ⟨(c.modulus.access p hp).1, (c.modulus.access p hp).2, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hp))))⟩
  · refine ⟨c.link.extent, ?_⟩
    intro p hp; exact ⟨(c.link.access p hp).1, (c.link.access p hp).2, Or.inl (Or.inr (Or.inl hp))⟩
  · intro p hp; exact ⟨(c.outputRead p hp).1, (c.outputRead p hp).2, Or.inr hp⟩
  · intro p hp; exact ⟨(c.outputWrite p hp).1, (c.outputWrite p hp).2, hp⟩
  · intro p hp; exact ⟨(c.codeAccess p hp).1, (c.codeAccess p hp).2, hp⟩
  · intro p exec write; exact c.resultCode p ⟨write.2, exec.2⟩

private theorem weaken {base : Val} {inner outer : Authority} {s t : Cpu} {ops events}
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer)
    (path : Replay instructions base inner s ops events t) : Replay instructions base outer s ops events t := by
  induction path with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih


local notation "Invocation" => Crypto.Ed25519.ScalarAdd.X86_64.Standard.Invocation instructions
local notation "scopeAt" => Crypto.Ed25519.ScalarAdd.X86_64.Standard.scopeAt instructions

def expected (s : Cpu) : NumberBytes := referenceBytes (encodeLimbs (readLimbs s.mem (s.regs.get .rdi)))
  (encodeLimbs (readLimbs s.mem (s.regs.get .rsi))) (encodeLimbs (readLimbs s.mem (s.regs.get .rdx)))

abbrev serial (s : Cpu) := execute code s

private def serialEffect {size : Nat} {base : Val} (c : Invocation size base) :=
  serial_effect c.cpu c.live
    (fun j => c.outside _ c.modulus.extent c.resultModulus j (Nat.lt_of_lt_of_le j.isLt c.modulusLength))
    (fun j => c.outside _ c.link.extent c.resultLink j j.isLt) c.returnCanonical

private theorem clipped_path {size : Nat} {base : Val} (c : Invocation size base) :
    ∃ events, Replay instructions base (clipped c).authority c.cpu code events (serial c.cpu) := by
  let small := clipped c
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have running := (serialEffect c).2.1
  exact fragment_replay image_checked pc small.image small.codeAuthority
    (data_grants small.windows operands_checked running) running

private theorem machine_path {size : Nat} {base : Val} (c : Invocation size base) :
    ∃ events, Replay instructions base c.authority c.cpu code events (serial c.cpu) ∧
      (∀ e ∈ events, CallAccess (scopeAt size base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) := by
  let small := clipped c
  obtain ⟨events, path⟩ := clipped_path c
  have owned := path.borrowed_accesses small.permissions
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  exact ⟨events, weaken subset path, owned⟩

private theorem scheduled {size : Nat} {base : Val} (c : Invocation size base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.authority c.cpu code events (serial c.cpu) ∧
      ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ events.length ≤ 29 ∧
      Result c (expected c.cpu) out ∧ ∀ e ∈ events, CallAccess (scopeAt size base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, machine, owned⟩ := machine_path c
  obtain ⟨memory, live, ret, stack, status, regs⟩ := (serialEffect c)
  let a := readLimbs c.cpu.mem (c.cpu.regs.get .rdi)
  let b := readLimbs c.cpu.mem (c.cpu.regs.get .rsi)
  let m := readLimbs c.cpu.mem (c.cpu.regs.get .rdx)
  have reference : encodeLimbs (selectLimbs a b m) = expected c.cpu := by
    rw [expected, referenceBytes]
    simp only [encoded_value]
    exact congrArg (toLE 32) (selectLimbs_value _ _ _ c.leftBound c.rightBound)
  obtain ⟨out, run, result⟩ := result_from_replay c env _ machine owned _ _ _ reference memory live status ret stack regs
  refine ⟨out, events, machine, run, ?_, result, owned⟩
  rw [machine.event_count]
  decide +kernel

theorem serialResult {size : Nat} {base : Val} (c : Invocation size base) :
    ∃ events, Replay instructions base (clipped c).authority c.cpu code events (serial c.cpu) ∧
      Result c (expected c.cpu) (serial c.cpu) := by
  obtain ⟨events, path⟩ := clipped_path c
  obtain ⟨memory, live, ret, stack, status, regs⟩ := serialEffect c
  let a := readLimbs c.cpu.mem (c.cpu.regs.get .rdi)
  let b := readLimbs c.cpu.mem (c.cpu.regs.get .rsi)
  let m := readLimbs c.cpu.mem (c.cpu.regs.get .rdx)
  have reference : encodeLimbs (selectLimbs a b m) = expected c.cpu := by
    rw [expected, referenceBytes]
    simp only [encoded_value]
    exact congrArg (toLE 32) (selectLimbs_value _ _ _ c.leftBound c.rightBound)
  have erase (s : Cpu) (h : Result c (expected c.cpu) {s with mem := s.mem}) : Result c (expected c.cpu) s := by
    cases s
    exact h
  have resolved := result_from_memory c (serial c.cpu) path (serial c.cpu).mem
    (KeepsBorrowed.refl _ _) _ _ _ reference memory live status ret stack regs
  exact ⟨events, path, erase (serial c.cpu) resolved⟩

#print axioms serialResult

def specification (size : Nat) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation size
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt size base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result c := Result c (expected c.cpu)
  stepBound := fun _ => 29
  scheduled := fun {base} c env events out => ScheduledExecution instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters addressRegisters a.cpu b.cpu

theorem equal_for (size : Nat) : Stateless.Equal (specification size).requirements := by
  refine (specification size).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    have trace := runA.public_trace runB operands_checked same
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end Crypto.Ed25519.ScalarAdd.X86_64.Standard

namespace Crypto.Ed25519.ScalarAdd.X86_64.ed25519_scalar_add
def requirements := (Crypto.Ed25519.ScalarAdd.X86_64.Standard.specification 136).requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.Ed25519.ScalarAdd.X86_64.Standard.equal_for 136
end Crypto.Ed25519.ScalarAdd.X86_64.ed25519_scalar_add
