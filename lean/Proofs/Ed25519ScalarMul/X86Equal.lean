import Proofs.Ed25519ScalarMul.X86Trace

namespace Crypto.Ed25519.ScalarMul.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.ScalarMulImage.X86_64 (instructions)
open Crypto.P256.ModMul (referenceBytes)
open Crypto.P256.ModMul.X86_64 (NativeResult PublicPointers readLimbs pushed_byte)
open Crypto.X86_64.LocalReplay (Replay ScheduledExecution fragment_replay)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read byteView_read64 platformState savedReg)
open EthLib.Base.ByteOrder (ofLE toLE)

def encoded (w : Words) := toLE 32 w.value

def expected (s : Cpu) := referenceBytes (encoded (readLimbs s.mem (tableRegion s).base))
  (encoded (readLimbs s.mem (leftRegion s).base))
  (encoded (readLimbs s.mem (rightRegion s).base))

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  result : encoded (readLimbs out.mem (resultRegion c.cpu).base) = expected c.cpu
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  returnCode : out.regs.get .rax = 0
  callee : ∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (callScope base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    ¬(scratchRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem result_reference {base : Val} (c : Invocation base) {out : Cpu} {answer : Words}
    (result : NativeResult (reordered c.cpu) out answer) : encoded answer = expected c.cpu := by
  obtain ⟨m, a, b⟩ := c.initial
  simpa only [encoded, expected, m, a, b] using result.value

private theorem output_byte_protected {base : Val} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (callScope base c.cpu).protected ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

private theorem output_read {base : Val} (c : Invocation base) {serial : Cpu} {memory : Mem} {answer : Words}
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

private theorem assembled_result {base : Val} (c : Invocation base) {serial : Cpu} {memory : Mem} {answer : Words}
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

private theorem realize {base : Val} (c : Invocation base) (env : c.Environment)
    {s : Cpu} {events : List Event} {answer : Words} (path : Replay instructions base c.authority c.cpu code events s)
    (effect : NativeResult (reordered c.cpu) s answer) (ok : s.regs.get .rax = 0) :
    ∃ out, ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ Result c out := by
  obtain ⟨m, run, state⟩ := path.scheduled env c.permissions c.codeProtected 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at run
  exact ⟨_, run, assembled_result c state effect ok path.platform⟩

private theorem scheduled {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay instructions base c.authority c.cpu code events (execute code c.cpu) ∧
      ScheduledExecution instructions base c.authority env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨answer, proof, ok⟩ := native_result c
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := fragment_replay image_checked pc c.code c.codeRights (nativeGrants c) proof.live
  obtain ⟨out, native, result⟩ := realize c env path proof ok
  exact ⟨out, events, path, native, result, path.borrowed_accesses c.permissions⟩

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

namespace ed25519_scalar_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, path, native, result, accesses⟩ := scheduled c env
    exact ⟨out, events, native, path.event_count.le, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ accesses e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, pathA, nativeA, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, pathB, nativeB, _, _⟩ := scheduled b envB
    have trace := pathA.observes.trans ((public_trace a b same).trans pathB.observes.symm)
    rw [← trace] at nativeB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

#print axioms equal

end ed25519_scalar_mul

end Crypto.Ed25519.ScalarMul.X86_64
