import Proofs.BlsSecretKey.RISCVContract
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (within_scope aligned_link)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs wordAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.RISCV64 (Replay ScheduledExecution execute)
open Crypto.Kzg.FrFromDigest (digestWords)
open EthLib.Base.ByteOrder (toLE)

private theorem output_held {base : Addr} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (scope base c.cpu).protected
      ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.outputExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

private theorem output_words {base : Addr} (c : Invocation base) {native out : CPU} {w : Words}
    (memory : native.mem = writeLimbs c.cpu.mem (outputRegion c.cpu).base w)
    (agreement : BorrowAgreement (scope base c.cpu).protected native out) :
    readLimbs out.mem (outputRegion c.cpu).base = w := by
  have word (i : Fin 4) :
      out.mem.read64 ((outputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = wordAt w i.val := by
    rw [read64_eq_of_cells _ (fun j => (agreement.memory _ (output_held c i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  cases w
  simp [readLimbs, wordAt] at h0 h1 h2 h3 ⊢
  exact ⟨h0, h1, h2, h3⟩

private theorem result_from_serial {base : Addr} (c : Invocation base) {native out : CPU}
    (serial : SerialResult c.cpu native c.accepted)
    (agreement : BorrowAgreement (scope base c.cpu).protected native out) : Result c out := by
  have reg (r : Reg) : out.reg r = native.reg r := by simp [CPU.reg, agreement.registers]
  refine ⟨?_, ?_, agreement.pc.symm.trans (serial.returns.trans (aligned_link _ c.returnAligned)),
    fun r saved => (reg _).trans (serial.saved r saved), ?_⟩
  · rw [reg, serial.status]
    rfl
  · intro bytes expected
    have accepts : c.accepted = true := by simp [Invocation.accepted, expected]
    have facts := c.accepted_correct.mp accepts
    have memory := serial.memory
    rw [if_pos accepts] at memory
    change keyValue c.key ≠ 0 ∧ keyValue c.key < EthLib.Cryptography.Bls.Fr.modulus at facts
    have output := output_words c memory agreement
    rw [output, key_words]
    exact Option.some.inj ((reference_valid c.key facts.1 facts.2).symm.trans expected)
  · intro p held preserve
    refine (agreement.memory p held).symm.trans ?_
    rw [serial.memory]
    by_cases accepted : c.accepted = true
    · rw [if_pos accepted, writeLimbs]
      apply writeWords_outside
      apply caller_outside_delta _ c.outputExtent p
      rcases preserve with rejected | outside
      · simp [Invocation.accepted, rejected] at accepted
      · exact outside
    · rw [if_neg accepted]

set_option maxRecDepth 18000 in
private theorem path_bound (accepted : Bool) : (path accepted).length ≤ 123 := by
  cases accepted <;> decide +kernel

set_option maxRecDepth 18000 in
theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out head check tail, Path base c.cpu c.accepted head check tail ∧
      ScheduledExecution instructions base env.schedule 0 c.cpu (path c.accepted) (head ++ check ++ tail) out ∧
      (head ++ check ++ tail).length ≤ 123 ∧ Result c out ∧
      ∀ e ∈ head ++ check ++ tail, ∀ access ∈ e, CallAccess (scope base c.cpu) (memoryEvent access) := by
  obtain ⟨head, check, tail, native⟩ := replay c.cpu c.entry c.image c.grants c.table c.tableAligned c.modulus
    c.accepted c.accepted_correct
  have checked := native.full
  have accesses := checked.borrowed_accesses c.permissions
  obtain ⟨out, run, agreement⟩ := checked.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he access ha => within_scope (accesses e he access ha)) c.code_held
  have limit : (head ++ check ++ tail).length ≤ 123 := by
    rw [checked.event_count]
    exact path_bound c.accepted
  exact ⟨out, head, check, tail, native, run, limit,
    result_from_serial c (serial c.cpu c.modulus c.accepted c.accepted_correct) agreement, accesses⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scope base call.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := 123
  scheduled := fun {base} call env events out =>
    ScheduledExecution instructions base env.schedule 0 call.cpu (path call.accepted) events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution instructions base env.schedule 0 call.cpu (path call.accepted) events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

set_option maxRecDepth 18000 in
theorem symbolicEqual : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, head, check, tail, _, native, bound, result, allowed⟩ := scheduled call env
    refine ⟨out, head ++ check ++ tail, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨access, here, rfl⟩ := List.mem_map.mp ha
    exact allowed e he access here
  · intro base a b envA envB same _
    obtain ⟨outA, headA, checkA, tailA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, headB, checkB, tailB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    have agrees : a.accepted = b.accepted := by
      simpa only [Bool.eq_iff_iff, a.accepted_correct, b.accepted_correct] using same.acceptance
    rw [← agrees] at runB
    have observed := public_trace same a.accepted a.modulus b.modulus a.accepted_correct
      (by rw [agrees]; exact b.accepted_correct) runA runB
    rw [← observed] at scheduledB
    exact ⟨outA, outB, headA ++ checkA ++ tailA, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base call env profile events out cost run
    exact run.1

end Crypto.BlsSecretKey.RISCV64
