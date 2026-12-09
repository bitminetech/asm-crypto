import Proofs.BlsFpMul.X86StandardCall
import Proofs.BlsFpMul.EthLibAdapter

namespace Crypto.BlsFpMul.X86_64.StandardCall

open Crypto.BlsFpMul.X86_64

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.Kzg.FrMul (pack)

open Crypto.X86_64 (Event ReportedAccess byteView byteView_read byteView_read64 platformState savedReg)
open EthLib.Base.ByteOrder (ofLE toLE)

def encoded (w : Words) := toLE 48 w.value

def expected (s : Cpu) := ethlibBytes (encoded (readLimbs s.mem (leftRegion s).base))
  (encoded (readLimbs s.mem (rightRegion s).base))

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  result : encoded (readLimbs out.mem (resultRegion c.cpu).base) = expected c.cpu
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  callee : ∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (callScope base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    ¬(scratchRegion c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem decode_encoded (w : Words) : ofLE (encoded w) = w.value := by
  rw [encoded, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem result_reference {base : Val} (c : Invocation base) {out : Cpu} {answer : Words}
    (result : NativeResult c.cpu out answer) : encoded answer = expected c.cpu := by
  have left := c.leftWord
  have right := c.rightWord
  change wordsAt (afterSave c.cpu).mem (c.cpu.regs.get .rdi) = wordsAt c.cpu.mem (c.cpu.regs.get .rdi) at left
  change wordsAt (afterSave c.cpu).mem (c.cpu.regs.get .rsi) = wordsAt c.cpu.mem (c.cpu.regs.get .rsi) at right
  have relation := result.value
  rw [left, right, pack_words, pack_words] at relation
  unfold expected
  rw [ethlib_agreement]
  unfold referenceBytes
  simp only [decode_encoded]
  exact congrArg (toLE 48) relation

private theorem output_byte_protected {base : Val} (c : Invocation base) (i : Fin 6) (j : Fin 8) :
    (callScope base c.cpu).protected ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  apply Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega)

private theorem output_read {base : Val} (c : Invocation base) {serial : Cpu} {memory : Mem} {answer : Words}
    (same : KeepsBorrowed (callScope base c.cpu) serial.mem.read memory.read)
    (effect : NativeResult c.cpu serial answer) : readLimbs memory (resultRegion c.cpu).base = answer := by
  have word (i : Fin 6) : memory.readSize .q ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      nthWord answer i.val := by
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
  have f := word 4
  have g := word 5
  cases answer
  simp [readLimbs, nthWord, byteView_read64] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

private theorem returned_regs {s out : Cpu} {answer : Words} (effect : NativeResult s out answer) :
    ∀ r : Fin 6, out.regs.get (savedReg r) = s.regs.get (savedReg r) := by
  intro r
  fin_cases r
  all_goals first | exact effect.rbx | exact effect.rbp | exact effect.r12 | exact effect.r13 | exact effect.r14 | exact effect.r15

private theorem assembled_result {base : Val} (c : Invocation base) {serial : Cpu} {memory : Mem} {answer : Words}
    (same : KeepsBorrowed (callScope base c.cpu) serial.mem.read memory.read)
    (effect : NativeResult c.cpu serial answer) (platform : platformState serial = platformState c.cpu) :
    Result c {serial with mem := memory} := by
  have value := (congrArg encoded (output_read c same effect)).trans (result_reference c effect)
  refine ⟨value, effect.returns, effect.stack, effect.status, effect.live, fun r => returned_regs (out := serial) effect r, platform, ?_⟩
  intro p held offResult offScratch
  refine (same p held).trans ?_
  have boundR := caller_outside_delta _ c.resultExtent p offResult
  have boundS := caller_outside_delta _ c.scratch.extent p offScratch
  have cell : (byteView serial.mem).cells p = (byteView c.cpu.mem).cells p := by
    rw [effect.memory]
    exact (writeWords_outside _ _ _ _ _ boundR).trans (pushed_byte c.cpu p boundS)
  simpa only [byteView_read] using read8_of_cell p cell

private theorem realize {base : Val} (c : Invocation base) (env : c.Environment)
    {s : Cpu} {events : List Event} {answer : Words} (path : Replay base c.authority c.cpu stagedCode events s)
    (effect : NativeResult c.cpu s answer) :
    ∃ out, ScheduledExecution base c.authority env 0 c.cpu events out ∧ Result c out := by
  obtain ⟨m, run, state⟩ := path.scheduled env c.permissions c.codeProtected 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at run
  exact ⟨_, run, assembled_result c state effect path.platform⟩

private theorem scheduled {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay base c.authority c.cpu stagedCode events (execute stagedCode c.cpu) ∧
      ScheduledExecution base c.authority env 0 c.cpu events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (callScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have proof := native_result c.cpu base c.inputs c.stackExtent c.resultExtent c.stackResult c.returnCanonical
  have pc : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, path⟩ := fragment_replay (ops := stagedCode) image_checked pc c.code c.codeRights (call_grants c.inputs c.dataRights) proof.live
  obtain ⟨out, native, result⟩ := realize c env path proof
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
  stepBound := fun _ => stagedCode.length
  scheduled := fun {base} c env events out => ScheduledExecution base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := PublicPointers a.cpu b.cpu

namespace bls_fp_mul_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, path, native, result, accesses⟩ := scheduled c env
    exact ⟨out, events, native, path.event_count.le, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ accesses e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, pathA, nativeA, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, pathB, nativeB, _, _⟩ := scheduled b envB
    have trace := pathA.observes.trans ((public_trace a.inputs b.inputs same).trans pathB.observes.symm)
    rw [← trace] at nativeB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

#print axioms equal

end bls_fp_mul_standard

end Crypto.BlsFpMul.X86_64.StandardCall
