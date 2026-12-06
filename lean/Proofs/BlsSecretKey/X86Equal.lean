import Proofs.BlsSecretKey.X86Path
import Proofs.HMACSHA256.BorrowedNative
import Proofs.X86_64.Entry
import Proofs.ModularAdd.ARMMemory

namespace Crypto.BlsSecretKey.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.Kzg.FrFromDigest.X86_64 (observe observe_append)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd.X86_64 (writeLimbs wordAt)
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read byteView_read64 savedReg platformState)
open Crypto.X86_64.FieldReplay (Replay ScheduledExecution)
open EthLib.Base.ByteOrder (toLE)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  status : out.regs.get .rax = BlsSecretKey.status c.key
  output : ∀ bytes, reference c.key = some bytes →
    toLE 32 (readLimbs (byteView out.mem) (resultRegion c.cpu).base).value = bytes
  returns : out.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p →
    (reference c.key = none ∨ ¬(resultRegion c.cpu).Contains p) → out.mem.read p = c.cpu.mem.read p

private theorem output_held {base : Val} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (scope base c.cpu).protected
      ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.outputExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

private theorem output_words {base : Val} (c : Invocation base) {native out : Mem} {w : Words}
    (memory : byteView native = writeLimbs (byteView c.cpu.mem) (resultRegion c.cpu).base w)
    (kept : KeepsBorrowed (scope base c.cpu) native.read out.read) :
    readLimbs (byteView out) (resultRegion c.cpu).base = w := by
  have word (i : Fin 4) :
      (byteView out).read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = wordAt w i.val := by
    rw [← byteView_read64]
    have agree : out.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
        native.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact kept _ (output_held c i ⟨j, hj⟩)
    rw [agree, byteView_read64, memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  cases w
  simp [readLimbs, wordAt] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

private theorem result_from_serial {base : Val} (c : Invocation base) {native : Cpu}
    (result : SerialResult c.cpu native c.accepted) (platform : platformState native = platformState c.cpu)
    (out : Mem) (kept : KeepsBorrowed (scope base c.cpu) native.mem.read out.read) :
    Result c {native with mem := out} := by
  refine ⟨result.status, ?_, result.returns, result.stack, result.live, ?_, platform, ?_⟩
  · intro bytes expected
    have accepts : c.accepted = true := by simp [Invocation.accepted, expected]
    have facts := c.accepted_correct.mp accepts
    have memory := result.memory
    rw [if_pos accepts] at memory
    change keyValue c.key ≠ 0 ∧ keyValue c.key < EthLib.Cryptography.Bls.Fr.modulus at facts
    have output := output_words c memory kept
    change toLE 32 (readLimbs (byteView out) (resultRegion c.cpu).base).value = _
    rw [output, key_words]
    exact Option.some.inj ((reference_valid c.key facts.1 facts.2).symm.trans expected)
  · intro i
    exact result.registers _ (by revert i; decide +kernel)
  · intro p held preserve
    refine (kept p held).trans ?_
    have cell : (byteView native.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [result.memory]
      by_cases accepted : c.accepted = true
      · rw [if_pos accepted, writeLimbs]
        apply writeWords_outside
        apply caller_outside_delta _ c.outputExtent p
        rcases preserve with rejected | outside
        · simp [Invocation.accepted, rejected] at accepted
        · exact outside
      · rw [if_neg accepted]
    simpa only [byteView_read] using read8_of_cell p cell

private theorem path_bound (accepted : Bool) : (path accepted).length ≤ 28 := by
  cases accepted <;> decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4600000 in
private theorem scheduled {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay decodeChunk instructions base c.authority c.cpu (path c.accepted) events
        (execute (path c.accepted) c.cpu) ∧
      ScheduledExecution decodeChunk instructions base c.authority env 0 c.cpu events out ∧
      events.length ≤ 28 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, pathRun⟩ := replay c
  have linked : poolWords c.cpu c.cpu.rip = Crypto.Kzg.FrSub.modulusWords := by rw [c.entry]; exact c.modulus
  have serial := serial c.cpu c.live linked c.target c.returnCanonical c.keeps_link c.accepted c.accepted_correct
  have code (j : Nat) (inside : j < Crypto.Keccak256.byteLength instructions) :
      (scope base c.cpu).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inl (caller_region_contains_offset _ c.codeExtent j inside))
  obtain ⟨mem, ran, kept⟩ := pathRun.scheduled env c.permissions code 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at ran
  exact ⟨_, events, pathRun, ran, by rw [pathRun.event_count]; exact path_bound c.accepted,
    result_from_serial c serial (Replay.keeps_platform pathRun) mem kept, pathRun.borrowed_accesses c.permissions⟩

private def observations (base key output stack : Val) (accepts : Bool) : List Event :=
  prefixEvents base key ++ returnEvents accepts (base + if accepts then 84#64 else 105#64) output stack

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4200000 in
private theorem observe_path {base : Val} (c : Invocation base) :
    observe (path c.accepted) c.cpu =
      some (observations base (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi) (c.cpu.regs.get .rsp) c.accepted) := by
  have linked : poolWords c.cpu c.cpu.rip = Crypto.Kzg.FrSub.modulusWords := by rw [c.entry]; exact c.modulus
  let before := execute prefixCode c.cpu
  have d : Decision c.cpu before := decision c.cpu c.live linked c.target
  have regOut : before.regs.get .rsi = c.cpu.regs.get .rsi := d.kept _ (by simp)
  have stack : before.regs.get .rsp = c.cpu.regs.get .rsp := d.kept _ (by simp)
  have branch := (serial c.cpu c.live linked c.target c.returnCanonical c.keeps_link c.accepted c.accepted_correct).branchTarget
  have trajectory : before.rip = base + if c.accepted then 84#64 else 105#64 :=
    branch.trans (congrArg (fun p => p + _) c.entry)
  rw [path, observe_append, entry_observations c, observe_return before d.live c.accepted,
    regOut, stack, trajectory]
  rfl

private theorem public_trace {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {left right : List Event}
    (one : Replay decodeChunk instructions base a.authority a.cpu (path a.accepted) left
      (execute (path a.accepted) a.cpu))
    (two : Replay decodeChunk instructions base b.authority b.cpu (path b.accepted) right
      (execute (path b.accepted) b.cpu)) : left = right := by
  have accepts : a.accepted = b.accepted := by
    simpa only [Bool.eq_iff_iff, a.accepted_correct, b.accepted_correct] using same.acceptance
  have first := (Replay.observed one).symm.trans (observe_path a)
  have last := (Replay.observed two).symm.trans (observe_path b)
  rw [same.source, same.output, same.stack, accepts] at first
  exact Option.some.inj (first.trans last.symm)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := 28
  scheduled := fun {base} call env events out =>
    ScheduledExecution decodeChunk instructions base call.authority env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution decodeChunk instructions base call.authority env 0 call.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_secret_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    rw [← public_trace same runA runB] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost run
    exact run.1

#print axioms equal
end bls_secret_key
end Crypto.BlsSecretKey.X86_64
