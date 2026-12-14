import Proofs.Ed25519ScalarMul.X86Equal
import Proofs.Ed25519FeMul.X86AmbientSchedule
import Proofs.X86_64.FieldReplay

namespace Crypto.X86_64.LocalReplay

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess ReadsAgree)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (memory_effect local_accesses_overlay)
open Crypto.Keccak256 (byteLength)
theorem scheduled_owned {bytes : List (Array UInt8)} {base : Val} {authority : Authority} {s t : Cpu} {code : List Instr} {events : List Event}
    (run : Replay bytes base authority s code events t) {scope : BorrowScope} (env : Environment scope)
    (accesses : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) (image : ∀ j < byteLength bytes, scope.protected (base + BitVec.ofNat 64 j))
    (tick : Nat) (m : Mem) (same : KeepsBorrowed scope s.mem.read m.read) :
    ∃ out, ScheduledExecution bytes base authority env tick {s with mem := m} events {t with mem := out} ∧
      KeepsBorrowed scope t.mem.read out.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, same⟩
  | @step s t i tail events data live fetched form observed grants later ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have before : KeepsBorrowed scope s.mem.read incoming.read := same.trans (env.keeps tick current)
    have owned : CallAccess scope (ReportedAccess s.rip i data) :=
      accesses _ (List.mem_cons_self ..)
    have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
    obtain ⟨effect, _, memory, stepState⟩ := memory_effect i s incoming data form live observed read
    have after : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply incoming).read := by
      rw [memory]
      exact effect.keeps before
    have rest : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
      intro e hit; exact accesses e (List.mem_cons_of_mem _ hit)
    obtain ⟨out, executed, preserved⟩ := ih rest (tick + 1) (effect.apply incoming) after
    have fetchSame : fetch bytes base {s with mem := incoming} = fetch bytes base s := by
      exact Crypto.X86_64.FieldReplay.fetch_agrees (decoder := Crypto.Kzg.FrMul.X86_64.decodeChunk) before image
    have atSite := fetchSame.trans fetched
    have observed' : Crypto.Kzg.FrMul.X86_64.dataAccesses current i = some data := by
      rw [local_accesses_overlay, observed]
    refine ⟨out, .step live atSite form observed' grants ?_, preserved⟩
    change ScheduledExecution bytes base authority env (tick + 1)
      (X86.step i {s with mem := incoming}) events {t with mem := out}
    rw [stepState]
    exact executed

end Crypto.X86_64.LocalReplay

namespace Crypto.Ed25519.ScalarMul.X86_64.Standard

variable [layout : ModulusLayout]
open X86 Crypto.Baseline
open Crypto.Ed25519.ScalarMul.X86_64
open Crypto.Ed25519.ScalarMulImage.X86_64 (instructions)
open Crypto.P256.ModMul.X86_64 (NativeResult PublicPointers)
open Crypto.X86_64.LocalReplay (Replay ScheduledExecution fragment_replay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute)

open X86 Crypto.Baseline

open Crypto.P256.ModMul (Modulus referenceBytes)
open Crypto.P256.ModMul.X86_64 (NativeResult PublicPointers readLimbs pushed_byte)

open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read byteView_read64 platformState savedReg)
open EthLib.Base.ByteOrder (ofLE toLE)


structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : Crypto.X86_64.LocalReplay.loaded instructions base cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  leftAligned : (leftRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  tableAligned : (tableRegion cpu).base.toNat % 8 = 0
  codeExtent : (codeRegion base).Valid
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  left : Readable (leftRegion cpu) authority
  right : Readable (rightRegion cpu) authority
  table : Readable (tableRegion cpu) authority
  stackExtent : (stackRegion cpu).Valid
  stackResult : (stackRegion cpu).Disjoint (resultRegion cpu)
  scratch : Readable (scratchRegion cpu) authority
  scratchWrite : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  scratchLeft : (scratchRegion cpu).Disjoint (leftRegion cpu)
  scratchRight : (scratchRegion cpu).Disjoint (rightRegion cpu)
  scratchTable : (scratchRegion cpu).Disjoint (tableRegion cpu)
  link : Readable (linkRegion cpu) authority
  resultLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  resultRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  resultTable : (resultRegion cpu).Disjoint (tableRegion cpu)
  resultCode : (resultRegion cpu).Disjoint (codeRegion base)
  scratchCode : (scratchRegion cpu).Disjoint (codeRegion base)
  resultExtent : (resultRegion cpu).Valid
  resultWrite : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  modulus : Modulus (readLimbs cpu.mem (tableRegion cpu).base).value
    (cpu.mem.readSize .q ((tableRegion cpu).base + 32#64)).toNat
  rightBound : (readLimbs cpu.mem (rightRegion cpu).base).value < (readLimbs cpu.mem (tableRegion cpu).base).value

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

noncomputable def clipped {base : Val} (c : Invocation base) : Crypto.Ed25519.ScalarMul.X86_64.Invocation base := by
  let sc := callScope base c.cpu
  let auth : Authority := ⟨fun p => c.authority.readable p ∧ sc.protected p,
    fun p => c.authority.writable p ∧ sc.exclusive p,
    fun p => c.authority.executable p ∧ (codeRegion base).Contains p⟩
  refine { cpu := c.cpu, authority := auth, pc := c.pc, live := c.live, code := c.code,
           stackAligned := c.stackAligned, leftAligned := c.leftAligned, rightAligned := c.rightAligned,
           resultAligned := c.resultAligned, tableAligned := c.tableAligned, codeExtent := c.codeExtent,
           stackExtent := c.stackExtent, stackResult := c.stackResult, scratchLeft := c.scratchLeft,
           scratchRight := c.scratchRight, scratchTable := c.scratchTable, resultLeft := c.resultLeft,
           resultRight := c.resultRight, resultTable := c.resultTable, resultExtent := c.resultExtent,
           returnCanonical := c.returnCanonical, modulus := c.modulus, rightBound := c.rightBound,
           permissions := ⟨fun p h => h.2, fun p h => h.2, fun p h => Or.inl (Or.inl h.2)⟩,
           left := ?_, right := ?_, table := ?_, scratch := ?_, scratchWrite := ?_, link := ?_,
           resultWrite := ?_, codeAccess := ?_, executableReadOnly := ?_ }
  · intro p hp; exact ⟨(c.codeAccess p hp).1, (c.codeAccess p hp).2, hp⟩
  · intro p exec write
    rcases write.2 with hp | hp
    · exact c.resultCode p ⟨hp, exec.2⟩
    · exact c.scratchCode p ⟨hp, exec.2⟩
  · refine ⟨c.left.extent, ?_⟩
    intro p hp; exact ⟨(c.left.read p hp).1, (c.left.read p hp).2, Or.inl (Or.inr (Or.inr (Or.inl hp)))⟩
  · refine ⟨c.right.extent, ?_⟩
    intro p hp; exact ⟨(c.right.read p hp).1, (c.right.read p hp).2, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp))))⟩
  · refine ⟨c.table.extent, ?_⟩
    intro p hp; exact ⟨(c.table.read p hp).1, (c.table.read p hp).2, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hp))))⟩
  · refine ⟨c.scratch.extent, ?_⟩
    intro p hp; exact ⟨(c.scratch.read p hp).1, (c.scratch.read p hp).2, Or.inr (Or.inr hp)⟩
  · intro p hp; exact ⟨(c.scratchWrite p hp).1, (c.scratchWrite p hp).2, Or.inr hp⟩
  · refine ⟨c.link.extent, ?_⟩
    intro p hp; exact ⟨(c.link.read p hp).1, (c.link.read p hp).2, Or.inl (Or.inr (Or.inl hp))⟩
  · intro p hp; exact ⟨(c.resultWrite p hp).1, (c.resultWrite p hp).2, Or.inl hp⟩

private theorem weaken {base : Val} {inner outer : Authority} {s t : Cpu} {ops events}
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer)
    (path : Replay instructions base inner s ops events t) : Replay instructions base outer s ops events t := by
  induction path with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih

private theorem result_reference {base : Val} (c : Crypto.Ed25519.ScalarMul.X86_64.Invocation base) {out : Cpu} {answer : Words}
    (result : NativeResult (reordered c.cpu) out answer) : encoded answer = expected c.cpu := by
  obtain ⟨m, a, b⟩ := c.initial
  simpa only [encoded, expected, m, a, b] using result.value

private theorem output_byte_protected {base : Val} (c : Crypto.Ed25519.ScalarMul.X86_64.Invocation base) (i : Fin 4) (j : Fin 8) :
    (callScope base c.cpu).protected ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

private theorem output_read {base : Val} (c : Crypto.Ed25519.ScalarMul.X86_64.Invocation base) {serial : Cpu} {memory : Mem} {answer : Words}
    (same : KeepsBorrowed (callScope base c.cpu) serial.mem.read memory.read)
    (effect : NativeResult (reordered c.cpu) serial answer) : readLimbs memory (resultRegion c.cpu).base = answer := by
  have word (i : Fin 4) : memory.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      outputWord answer i.val := by
    have copy : memory.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        serial.mem.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j fits
      exact same _ (output_byte_protected c i ⟨j, fits⟩)
    rw [copy, byteView_read64, effect.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  cases answer
  simp [readLimbs, outputWord] at a b d e ⊢
  exact ⟨a, b, d, e⟩

private theorem assembled_result {base : Val} (c : Crypto.Ed25519.ScalarMul.X86_64.Invocation base) {serial : Cpu} {memory : Mem} {answer : Words}
    (same : KeepsBorrowed (callScope base c.cpu) serial.mem.read memory.read)
    (effect : NativeResult (reordered c.cpu) serial answer) (ok : serial.regs.get .rax = 0)
    (platform : platformState serial = platformState c.cpu) :
    Result c {serial with mem := memory} := by
  have value := (congrArg encoded (output_read c same effect)).trans (result_reference c effect)
  refine ⟨value, effect.returns, effect.stack, effect.live, ok, ?_, platform, ?_⟩
  · intro i
    refine (effect.saved i).trans ?_
    obtain ⟨i, bound⟩ := i
    interval_cases i <;> rfl
  intro p held offResult offScratch
  refine (same p held).trans ?_
  have boundR := caller_outside_delta _ c.resultExtent p offResult
  have boundS := caller_outside_delta _ c.scratch.extent p offScratch
  have cell : (byteView serial.mem).cells p = (byteView (pushedMemory (reordered c.cpu) 6)).cells p := by
    rw [effect.memory]
    exact writeWords_outside _ _ _ _ _ boundR
  exact (by simpa only [byteView_read] using read8_of_cell p cell :
    serial.mem.read p = (pushedMemory (reordered c.cpu) 6).read p).trans (pushed_byte (reordered c.cpu) p boundS)

def Result {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  Crypto.Ed25519.ScalarMul.X86_64.Result (clipped c) out

private theorem assembled_serial_result {base : Val}
    (c : Crypto.Ed25519.ScalarMul.X86_64.Invocation base) {serial : Cpu} {answer : Words}
    (effect : NativeResult (reordered c.cpu) serial answer) (ok : serial.regs.get .rax = 0)
    (platform : platformState serial = platformState c.cpu) : X86_64.Result c serial := by
  have result := assembled_result c (KeepsBorrowed.refl _ _) effect ok platform
  cases serial
  exact result

set_option maxRecDepth 12000 in
theorem serialResult {base : Val} (c : Invocation base) :
    ∃ events, Replay instructions base (clipped c).authority c.cpu code events (execute code c.cpu) ∧
      Result c (execute code c.cpu) := by
  let small := clipped c
  obtain ⟨answer, proof, ok⟩ := native_result small
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := fragment_replay image_checked pc small.code small.codeRights (nativeGrants small) proof.live
  exact ⟨events, path, assembled_serial_result small proof ok path.platform⟩

#print axioms serialResult

private theorem scheduled {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.authority c.cpu code events (execute code c.cpu) ∧
      ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let small := clipped c
  obtain ⟨answer, proof, ok⟩ := native_result small
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := fragment_replay image_checked pc small.code small.codeRights (nativeGrants small) proof.live
  have owned := path.borrowed_accesses small.permissions
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have full := weaken subset path
  obtain ⟨m, run, state⟩ := Crypto.X86_64.LocalReplay.scheduled_owned full env owned small.codeProtected 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at run
  exact ⟨_, events, full, run, assembled_result small state proof ok path.platform, owned⟩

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
  stepBound := fun _ => code.length
  scheduled := fun {base} c env events out => ScheduledExecution instructions base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicPointers (reordered a.cpu) (reordered b.cpu)

theorem equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, path, native, result, accesses⟩ := scheduled c env
    exact ⟨out, events, native, path.event_count.le, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ accesses e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, pathA, nativeA, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, pathB, nativeB, _, _⟩ := scheduled b envB
    have trace := pathA.observes.trans ((public_trace (clipped a) (clipped b) same).trans pathB.observes.symm)
    rw [← trace] at nativeB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

end Crypto.Ed25519.ScalarMul.X86_64.Standard

namespace Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul
def requirements : Crypto.Baseline.Stateless.Requirements := Standard.specification.requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Standard.equal
end Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul
