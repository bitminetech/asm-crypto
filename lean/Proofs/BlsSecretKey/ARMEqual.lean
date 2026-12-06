import Proofs.BlsSecretKey.ARMTrace
import Proofs.Poly1305.ARM64Scheduling
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsSecretKey.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.P256.ModAdd (Word Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.Kzg.FrFromDigest (digestAt digestWords)
open EthLib.Base.ByteOrder (toLE)

def Invocation.key {base : Word} (c : Invocation base) : KeyBytes :=
  digestAt c.cpu.mem (c.cpu.readReg64 .x0)

local instance (s : State) : Decidable (validKey s) :=
  inferInstanceAs (Decidable (_ ≠ 0 ∧ _ < EthLib.Cryptography.Bls.Fr.modulus))

def Invocation.accepted {base : Word} (c : Invocation base) : Bool := (reference c.key).isSome

theorem Invocation.accepted_correct {base : Word} (c : Invocation base) :
    c.accepted = true ↔ validKey c.cpu := by
  unfold Invocation.accepted
  rw [reference_eq]
  change (if validKey c.cpu then some (toLE 32 (keyValue c.key)) else none).isSome = true ↔ _
  by_cases h : validKey c.cpu <;> simp [h]

def Invocation.serialState {base : Word} (c : Invocation base) :=
  runDecoded (path c.accepted) c.cpu

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  status : out.readReg64 .x0 = BlsSecretKey.status c.key
  output : ∀ bytes, reference c.key = some bytes →
    toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value = bytes
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p →
    (reference c.key = none ∨ ¬(outputRegion c.cpu).Contains p) → out.mem.cells p = c.cpu.mem.cells p

private theorem result_held {base : Word} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (scope base c.cpu).protected
      ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.outputExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

private theorem output_words {base : Word} (c : Invocation base) {before out : State} {w : Words}
    (memory : before.mem = writeLimbs c.cpu.mem (outputRegion c.cpu).base w)
    (cells : SameCellsOn (scope base c.cpu).protected before.mem out.mem) :
    readLimbs out.mem (outputRegion c.cpu).base = w := by
  have word (i : Fin 4) :
      out.mem.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = wordAt w i.val := by
    rw [read64_eq_of_cells _ (fun j => (cells _ (result_held c i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  cases w
  simp [readLimbs, wordAt] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

private theorem allowed_path (accepted : Bool) :
    (path accepted).all Crypto.Poly1305.ARM64.localInstruction = true := by
  cases accepted <;> decide +kernel

private theorem saved_path (accepted : Bool) (s : State) :
    Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (runDecoded (path accepted) s) := by
  apply decoded_register_frame
  cases accepted <;> decide +kernel

private theorem path_length (accepted : Bool) : (path accepted).length ≤ 22 := by
  cases accepted <;> decide +kernel

set_option maxRecDepth 13000 in
set_option maxHeartbeats 5000000 in
private theorem result_from_serial {base : Word} (c : Invocation base) {before out : State}
    (serial : SerialResult c.cpu before c.accepted)
    (saved : Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved c.cpu before)
    (cpu : CPUProjection before = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu).protected before.mem out.mem) : Result c out := by
  have reg (r : Reg) : out.readReg64 r = before.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : State => t.readReg64 r) cpu).symm
  refine ⟨?_, ?_, (congrArg State.pc cpu).symm.trans serial.nativeReturn,
    (congrArg State.status cpu).symm.trans (serial.live.trans c.live), ?_, ?_⟩
  · rw [reg, serial.status]
    rfl
  · intro bytes expected
    have accepts : c.accepted = true := by simp [Invocation.accepted, expected]
    have facts := c.accepted_correct.mp accepts
    have memory := serial.memory
    rw [if_pos accepts] at memory
    change keyValue c.key ≠ 0 ∧ keyValue c.key < EthLib.Cryptography.Bls.Fr.modulus at facts
    have output := output_words c memory cells
    rw [output, key_words]
    exact Option.some.inj ((reference_valid c.key facts.1 facts.2).symm.trans expected)
  · refine ⟨?_, (congrArg State.sp cpu).symm.trans serial.stack,
      (congrArg State.vregs cpu).symm.trans saved.vectors,
      (congrArg State.fpsr cpu).symm.trans saved.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans saved.threadPointer⟩
    funext i
    unfold nonvolatile
    exact (reg _).trans (saved.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held preserve
    refine (cells p held).symm.trans ?_
    rw [serial.memory]
    by_cases accepts : c.accepted = true
    · rw [if_pos accepts, writeLimbs]
      apply writeWords_outside
      apply caller_outside_delta _ c.outputExtent p
      rcases preserve with rejected | outside
      · simp [Invocation.accepted, rejected] at accepts
      · exact outside
    · rw [if_neg accepts]

set_option maxRecDepth 13000 in
private theorem scheduled {base : Word} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Replay (image base) c.cpu (path c.accepted) events c.serialState ∧
      ScheduledExecution (image base) env 0 c.cpu events out ∧ events.length ≤ 22 ∧
      Result c out ∧ ∀ e ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent e) := by
  have accepted := c.accepted_correct
  obtain ⟨events, replay⟩ := native_trace c.entry c.live c.image c.reads c.tables c.modulus c.writable c.accepted accepted
  have allowed := allowed_path c.accepted
  obtain ⟨out, execution, cpu, cells⟩ := replay.scheduled allowed env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  have bound : events.length ≤ 22 := by rw [replay.event_count]; exact path_length c.accepted
  exact ⟨out, events, replay, execution, bound,
    result_from_serial c (serial c.cpu c.reads c.tables c.modulus c.writable c.accepted accepted)
      (saved_path c.accepted c.cpu) cpu cells, replay.borrowed_accesses allowed c.permissions⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 22
  scheduled := fun {base} call env events out => ScheduledExecution (image base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (image base) env 0 call.cpu events out ∧ cost = events.length
  samePublic := SamePublic

namespace bls_secret_key

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 13000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    have agrees : a.accepted = b.accepted := by
      simpa only [Bool.eq_iff_iff, a.accepted_correct, b.accepted_correct] using same.acceptance
    change Replay (image base) b.cpu (path b.accepted) eventsB b.serialState at runB
    rw [← agrees] at runB
    have observed := public_trace same a.accepted a.accepted_correct
      (by rw [agrees]; exact b.accepted_correct) runA runB
    rw [← observed] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost run
    exact run.1

#print axioms equal
end bls_secret_key
end Crypto.BlsSecretKey.ARM64
