import Proofs.Ed25519Add.X86Equal
import Proofs.Ed25519FeMul.X86AmbientSchedule
import Reference.Ed25519AddRFC
import Proofs.X25519Add.Borrow
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry

namespace Crypto.Ed25519.Add.X86_64.Standard

open Crypto.Ed25519.Add.X86_64

open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)

open Crypto.X25519.Add (addLastCarry38 addCarry38 addLimbs)
open Crypto.X25519.Add (RepresentsSum)
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (ReadsAgree byteView byteView_read byteView_read64 platformState savedReg Environment Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Poly1305.X86_64 (local_memory_effect localAccesses localAccesses_overlay)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Val) : Region := ⟨base, 76⟩
def stackRegion (s : Cpu) : Region := ⟨stackAddr s, 8⟩
def callScope (base : Val) (s : Cpu) : BorrowScope :=
  scope (resultAddr s) (leftAddr s) (rightAddr s)
    (fun p => (codeRegion base).Contains p ∨ (stackRegion s).Contains p)

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  code : loaded instructions base cpu
  live : cpu.ms = none
  stackAligned : (stackAddr cpu).toNat % 16 = 8
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  leftAligned : (leftAddr cpu).toNat % 8 = 0
  rightAligned : (rightAddr cpu).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (stackAddr cpu)) = true
  codeExtent : (codeRegion base).Valid
  linkExtent : (stackRegion cpu).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  separatesLeft : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  separatesRight : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  separatesCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  separatesLink : (fieldRegion (resultAddr cpu)).Disjoint (stackRegion cpu)
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  linkAccess : ∀ p, (stackRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  leftAccess : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  rightAccess : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → canonical p = true ∧ authority.readable p
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → canonical p = true ∧ authority.writable p

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

private theorem Invocation.grants {base : Val} (c : Invocation base) : Grants base c.authority c.cpu := by
  have size : byteLength instructions = 76 := by decide +kernel
  refine ⟨fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ (by simpa [size] using hi)),
    fun i hi => c.leftAccess _ (caller_region_contains_offset _ c.leftExtent _ hi),
    fun i hi => c.rightAccess _ (caller_region_contains_offset _ c.rightExtent _ hi),
    fun i hi => c.writable _ (caller_region_contains_offset _ c.resultExtent _ hi),
    fun i hi => c.linkAccess _ (caller_region_contains_offset _ c.linkExtent _ hi)⟩

private theorem Invocation.linkOutside {base : Val} (c : Invocation base) (j : Fin 8) :
    32 ≤ (stackAddr c.cpu + BitVec.ofNat 64 j.val - resultAddr c.cpu).toNat := by
  let p := stackAddr c.cpu + BitVec.ofNat 64 j.val
  have inLink : (stackRegion c.cpu).Contains p :=
    caller_region_contains_offset _ c.linkExtent _ j.isLt
  exact caller_outside_delta _ c.resultExtent p (fun hit => c.separatesLink p ⟨hit, inLink⟩)

private theorem Invocation.codeHeld {base : Val} (c : Invocation base) (i : Nat) (hi : i < 76) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  fixed_protected (Or.inl (caller_region_contains_offset _ c.codeExtent _ hi))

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

private def nthWord (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

private theorem store_as_words (m : Arm64.Memory) (p : Val) (w : Words) :
    storeWords m p w = Crypto.HMACSHA256.ARM64.writeWords m p (nthWord w) 4 := by
  simp [storeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord]

private theorem exact_arithmetic (a b : Words) :
    (Crypto.X25519.Add.addLastCarry38 (Crypto.X25519.Add.addCarry38
      (Crypto.X25519.Add.addLimbs a b))).value =
      Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (a.value + b.value)) := by
  have bound : Crypto.X25519.Add.packed (Crypto.X25519.Add.addCarry38
      (Crypto.X25519.Add.addLimbs a b)) < Crypto.X25519.Add.wordBound + 38 := by
    rw [Crypto.X25519.Add.packed_fold, Crypto.X25519.Add.packed_sum]
    apply Crypto.X25519.Add.first_fold_bound
    have ha := a.value_lt
    have hb := b.value_lt
    change a.value < Crypto.X25519.Add.wordBound at ha
    change b.value < Crypto.X25519.Add.wordBound at hb
    omega
  rw [Crypto.X25519.Add.last_fold_value _ bound, Crypto.X25519.Add.packed_fold,
    Crypto.X25519.Add.packed_sum]

def inputA (s : Cpu) := memoryWords s (leftAddr s)
def inputB (s : Cpu) := memoryWords s (rightAddr s)
def answer (s : Cpu) := addLastCarry38 (addCarry38 (addLimbs (inputA s) (inputB s)))

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r kept)

theorem program_end (s : Cpu) : execute program s = step returnInstr (execute body s) := by
  have shape : program = body ++ [returnInstr] := by simp [program, body, core, List.append_assoc]
  rw [shape]
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

def run (s : Cpu) := execute program s

attribute [local irreducible] run

set_option maxRecDepth 8192 in
private theorem nativeEffect {base : Val} (c : Invocation base) :
    byteView (run c.cpu).mem = storeWords (byteView c.cpu.mem) (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).rip = c.cpu.mem.readSize .q (stackAddr c.cpu) ∧
      (run c.cpu).regs.get .rsp = stackAddr c.cpu + 8#64 ∧ (run c.cpu).ms = none ∧
      (run c.cpu).regs.get .rax = 0 ∧
      (∀ r, r ∉ clobbers → r ≠ .rsp → (run c.cpu).regs.get r = c.cpu.regs.get r) ∧
      RepresentsSum (inputA c.cpu).bytes (inputB c.cpu).bytes (answer c.cpu).bytes := by
  let s := c.cpu
  let before := execute body s
  have kept (r : GPR) (h : r ∉ clobbers) : before.regs.get r = s.regs.get r :=
    body_frame body s c.live (fun _ h => h) r h
  obtain ⟨memory, running, zero, reference⟩ := body_serial s c.live
  change byteView before.mem = storeWords (byteView s.mem) (resultAddr s) (answer s) at memory
  have sp : before.regs.get .rsp = stackAddr s := kept _ (by decide)
  have pureReturn : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (stackAddr s) := by
    rw [sp, byteView_read64, byteView_read64, memory, store_as_words]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (c.linkOutside j))
  have ready : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  unfold run
  rw [program_end s, return_effect before ready (by rw [pureReturn]; exact c.returnCanonical)]
  refine ⟨memory, pureReturn, ?_, running, ?_, ?_, reference⟩
  · rw [Regs.get_set_same, sp]
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax)]
    exact zero
  · intro r keep away
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm away)]
    exact kept r keep

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  words : memoryWords out (resultAddr c.cpu) = answer c.cpu
  exactRepresentative : EthLib.Base.ByteOrder.ofLE (memoryWords out (resultAddr c.cpu)).bytes =
    Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry
      (EthLib.Base.ByteOrder.ofLE (inputA c.cpu).bytes + EthLib.Base.ByteOrder.ofLE (inputB c.cpu).bytes))
  fieldValue : EthLib.Base.ByteOrder.ofLE (memoryWords out (resultAddr c.cpu)).bytes % Crypto.Ed25519.Add.rfcPrime =
    Crypto.Ed25519.Add.rfcSum (inputA c.cpu).bytes (inputB c.cpu).bytes
  status : out.regs.get .rax = 0
  returns : out.rip = c.cpu.mem.readSize .q (stackAddr c.cpu)
  stack : out.regs.get .rsp = stackAddr c.cpu + 8#64
  live : out.ms = none
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.read p = c.cpu.mem.read p

noncomputable def clipped {base : Val} (c : Invocation base) : Crypto.Ed25519.Add.X86_64.Invocation base := by
  let sc := callScope base c.cpu
  let grants : Authority := ⟨fun p => c.authority.readable p ∧ sc.protected p,
    fun p => c.authority.writable p ∧ sc.exclusive p,
    fun p => c.authority.executable p ∧ (codeRegion base).Contains p⟩
  refine { cpu := c.cpu, authority := grants
           pc := c.pc, code := c.code, live := c.live, stackAligned := c.stackAligned
           resultAligned := c.resultAligned, leftAligned := c.leftAligned, rightAligned := c.rightAligned
           returnCanonical := c.returnCanonical, codeExtent := c.codeExtent, linkExtent := c.linkExtent
           resultExtent := c.resultExtent, leftExtent := c.leftExtent, rightExtent := c.rightExtent
           separatesLeft := c.separatesLeft, separatesRight := c.separatesRight
           separatesCode := c.separatesCode, separatesLink := c.separatesLink
           codeAccess := ?_, linkAccess := ?_, leftAccess := ?_, rightAccess := ?_, writable := ?_
           permissions := ⟨fun p h => h.2, fun p h => h.2, fun p h => fixed_protected (Or.inl h.2)⟩
           executableReadOnly := ?_ }
  · intro p hp; exact ⟨(c.codeAccess p hp).1, (c.codeAccess p hp).2, hp⟩
  · intro p hp; exact ⟨(c.linkAccess p hp).1, (c.linkAccess p hp).2, fixed_protected (Or.inr hp)⟩
  · intro p hp; exact ⟨(c.leftAccess p hp).1, (c.leftAccess p hp).2,
      Or.inl (Or.inr ⟨Or.inl hp, fun h => c.separatesLeft p ⟨h, hp⟩⟩)⟩
  · intro p hp; exact ⟨(c.rightAccess p hp).1, (c.rightAccess p hp).2,
      Or.inl (Or.inr ⟨Or.inr hp, fun h => c.separatesRight p ⟨h, hp⟩⟩)⟩
  · intro p hp; exact ⟨(c.writable p hp).1, (c.writable p hp).2, hp⟩
  · intro p executable writable
    exact c.separatesCode p ⟨writable.2, executable.2⟩

private theorem weaken {base : Val} {inner outer : Authority} {s t : Cpu} {ops events}
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer)
    (path : Replay instructions base inner s ops events t) : Replay instructions base outer s ops events t := by
  induction path with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih

private theorem scheduled_owned {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu}
    {code : List Instr} {events : List Event} (run : Replay bytes base authority s code events t)
    {scope : BorrowScope} (env : Environment scope) (accesses : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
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
    have owned := accesses _ (List.mem_cons_self ..)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := local_memory_effect i s incoming data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    have rest : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
      intro e hit; exact accesses e (List.mem_cons_of_mem _ hit)
    obtain ⟨out, executed, preserved⟩ := ih rest (tick + 1) (effect.apply incoming) after
    have atSite := (fetch_agrees before image).trans fetched
    have observed' : localAccesses current i = some data := by
      rw [localAccesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed


set_option maxRecDepth 8192 in
private theorem scheduledAdd {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.authority c.cpu program events (run c.cpu) ∧
      ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 23 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let small := clipped c
  have smallGrants : Grants base small.authority small.cpu := by
    have size : byteLength instructions = 76 := by decide +kernel
    refine ⟨fun i hi => small.codeAccess _ (caller_region_contains_offset _ small.codeExtent _ (by simpa [size] using hi)),
      fun i hi => small.leftAccess _ (caller_region_contains_offset _ small.leftExtent _ hi),
      fun i hi => small.rightAccess _ (caller_region_contains_offset _ small.rightExtent _ hi),
      fun i hi => small.writable _ (caller_region_contains_offset _ small.resultExtent _ hi),
      fun i hi => small.linkAccess _ (caller_region_contains_offset _ small.linkExtent _ hi)⟩
  obtain ⟨events, smallPath⟩ := path small.pc small.code small.live smallGrants small.executableReadOnly
  have owned := smallPath.borrowed_accesses small.permissions
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have machinePath := weaken subset smallPath
  have replay : Replay instructions base c.authority c.cpu program events (run c.cpu) := by
    simpa only [run] using machinePath
  have frame := replay_keeps_platform replay (fun _ h => h)
  have effect := nativeEffect c
  generalize run c.cpu = serialState at replay effect frame ⊢
  have code (i : Nat) (hi : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have size : byteLength instructions = 76 := by decide +kernel
    exact c.codeHeld i (by simpa [size] using hi)
  obtain ⟨mem, scheduled, kept⟩ := scheduled_owned replay env owned code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  obtain ⟨memory, ret, stack, live, zero, regs, reference⟩ := effect
  have word (i : Fin 4) : mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have agree : mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.readSize .q (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact kept _ (resultByteHeld c i ⟨j, hj⟩)
    rw [agree, byteView_read64, memory, store_as_words, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have reads : memoryWords {serialState with mem := mem} (resultAddr c.cpu) = answer c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨_, events, replay, scheduled, by rw [replay.event_count]; decide +kernel,
    ⟨reads, ?_, by rw [reads]; exact reference, zero, ret, stack, live, ?_, frame, ?_⟩,
    owned⟩
  · rw [reads, Crypto.X25519.Add.ofLE_words, Crypto.X25519.Add.ofLE_words, Crypto.X25519.Add.ofLE_words]
    exact exact_arithmetic _ _
  · intro i
    exact regs _ (by revert i; decide +kernel) (by revert i; decide +kernel)
  · intro p held outside
    refine (kept p held).trans ?_
    have cell : (byteView serialState.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory, store_as_words]
      exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultExtent p outside)
    simpa only [byteView_read] using read8_of_cell p cell

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => callScope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 23
  scheduled := fun {base} c env events out => ScheduledExecution instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SameAddress a.cpu b.cpu

namespace ed25519_fe_add

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 8192 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledAdd call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledAdd a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledAdd b envB
    have trace := public_trace runA runB same
    rw [← trace] at scheduledB
    exact ⟨outA, outB, eventsA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

#print axioms equal
end ed25519_fe_add
end Crypto.Ed25519.Add.X86_64.Standard
