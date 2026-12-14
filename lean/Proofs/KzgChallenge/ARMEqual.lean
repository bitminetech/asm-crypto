import Proofs.KzgChallenge.ARMSerial
import Proofs.KzgChallenge.ARMObservation
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 32768

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule LinkedExecution)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private theorem result_limbs {image : Image} {base : Word} {c : Invocation image base}
    {m n : Arm64.Memory} (cells : SameCellsOn (scope image base c.cpu).protected m n) :
    readLimbs m (resultRegion c.cpu).base = readLimbs n (resultRegion c.cpu).base := by
  have member : resultRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.exclusive_valid member
  have limb (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) =
      n.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    apply cells
    apply Or.inr
    refine ⟨resultRegion c.cpu, member, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change off + j.val < 32; have := j.isLt; omega)
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

private theorem transport_result {image : Image} {base : Word} {c : Invocation image base}
    {serial actual : State} (cpu : CPUProjection serial = CPUProjection actual)
    (cells : SameCellsOn (scope image base c.cpu).protected serial.mem actual.mem)
    (result : Result c serial) : Result c actual := by
  have reg (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  refine ⟨(reg _).trans result.success, ?_, (congrArg State.pc cpu).symm.trans result.returned,
    (congrArg State.status cpu).symm.trans result.live,
    ⟨?_, (congrArg State.sp cpu).symm.trans result.abi.stack,
      (congrArg State.vregs cpu).symm.trans result.abi.vectors,
      (congrArg State.fpsr cpu).symm.trans result.abi.fpsr,
      (congrArg State.tpidrEl0 cpu).symm.trans result.abi.threadPointer⟩,
    fun p held outside => (cells p held).symm.trans (result.frame p held outside)⟩
  · rw [← result_limbs cells]
    exact result.value
  · funext i
    exact (reg _).trans (congrFun result.abi.nonvolatile i)

structure Trace {image : Image} {base : Word} (c : Invocation image base)
    (events : List InstructionObservation) : Prop where
  phases : ∃ copied hashed before head sha args digest,
    ∃ h : HashPath c copied hashed head sha,
      BeforeReturn h before args digest ∧
        events = (((head ++ sha) ++ args) ++ digest) ++ returnEvents before

theorem trace_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {xs ys : List InstructionObservation}
    (left : Trace a xs) (right : Trace b ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, _, _, hA, dA, x⟩ := left.phases
  obtain ⟨_, _, _, _, _, _, _, hB, dB, y⟩ := right.phases
  rw [x, y, prepare_public same hA hB, hash_public same hA hB]
  obtain ⟨args, body⟩ := digest_public same dA dB
  rw [args, body, return_public same dA dB]

theorem run_call {image : Image} {base : Word} (c : Invocation image base) (env : c.Environment) :
    ∃ out events, Trace c events ∧
      LinkedSchedule (text image base) env 0 c.cpu events out ∧ events.length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scope image base c.cpu) (observedAccessEvent e) := by
  obtain ⟨copied, hashed, head, sha, hash⟩ := wrapper_runs_hash c
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨_, path, bound, result⟩ := finish_run returned
  obtain ⟨out, scheduled, cpu, cells⟩ := path.scheduled env c.authority 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, _, ⟨copied, hashed, before, head, sha, args, digest, hash, returned, rfl⟩,
    scheduled, bound, transport_result cpu cells result, path.borrowed_accesses c.authority⟩

abbrev Call (base : Word) := (image : Image) × Invocation image base

def SamePublicCall {base : Word} (a b : Call base) : Prop :=
  ∃ h : a.1 = b.1, SamePublic (h ▸ a.2) b.2

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call
  Environment := fun c => c.2.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope c.1 base c.2.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := fun c => Result c.2
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env events out => LinkedSchedule (text c.1 base) env 0 c.2.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (text c.1 base) env 0 c.2.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublicCall

namespace kzg_challenge

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, _, ran, bound, result, allowed⟩ := run_call c.2 env
    exact ⟨out, events, ran, bound, result, fun e hit access member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base c d envC envD same profile
    obtain ⟨imageC, c⟩ := c
    obtain ⟨imageD, d⟩ := d
    obtain ⟨sameImage, publicRegisters⟩ := same
    change imageC = imageD at sameImage
    subst imageD
    obtain ⟨outC, eventsC, left, runC, _, _, _⟩ := run_call c envC
    obtain ⟨outD, eventsD, right, runD, _, _, _⟩ := run_call d envD
    have sameEvents := trace_public publicRegisters left right
    rw [← sameEvents] at runD
    exact ⟨outC, outD, _, _, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩

#print axioms equal

end kzg_challenge
end Crypto.Kzg.Challenge.ARM64
