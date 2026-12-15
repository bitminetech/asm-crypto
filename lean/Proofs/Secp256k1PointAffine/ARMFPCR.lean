import Proofs.Secp256k1PointAffine.ARMEqual
import Proofs.Secp256k1ModPow.ARMFPCR
import Proofs.Ed25519PointEncode.ARM64FPCRCode
import Models.ARM64CallFrame

namespace Crypto.Secp256k1.PointAffine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar allFetchesScalar_usesCode scalarOfFetch scalarFPCRNeutral)

abbrev FramedCPU := Crypto.ARM64.CallFrame.State

private theorem scalar_from_base (bytes : List (Array UInt8)) (a b : Word) :
    allFetchesScalar (Crypto.Poly1305.ARM64.routineImage bytes a) =
      allFetchesScalar (Crypto.Poly1305.ARM64.routineImage bytes b) :=
  allFetchesScalar_usesCode _ _ rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem linkedScalar (base : Word) (routine : Image) :
    allFetchesScalar (imageAt base routine) = true := by
  cases routine with
  | wrapper =>
    change allFetchesScalar (Crypto.Poly1305.ARM64.routineImage PointAffineImage.ARM64.instructions base) = true
    rw [scalar_from_base _ _ 0#64]
    decide +kernel
  | leaf image => exact Crypto.Secp256k1.ModPow.ARM64.linkedScalar (powerBase base) image

def FrameScalarFPCR (hardware : Instr → FramedCPU → FramedCPU → Prop) : Prop :=
  ∀ op before after, scalarFPCRNeutral op = true → hardware op before after → after.fpcr = before.fpcr

inductive FramedSchedule (base : Word) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True))
    (hardware : Instr → FramedCPU → FramedCPU → Prop)
    (ambient : Nat → FramedCPU → FramedCPU) :
    Nat → FramedCPU → List InstructionObservation → FramedCPU → Prop where
  | nil (tick) (s) : FramedSchedule base env hardware ambient tick s [] s
  | step {tick} {s next out} {obs} {routine : Image} {op : Instr}
      (project : (ambient tick s).cpu = env.advance tick s.cpu)
      (running : (ambient tick s).cpu.status = .Running)
      (site : (imageAt base routine).fetch (ambient tick s).cpu.pc = some op)
      (fetched : (imageAt base routine).fetchMem (ambient tick s).cpu.mem (ambient tick s).cpu.pc = some op)
      (effect : hardware op (ambient tick s) next)
      (modeled : next.cpu = execute op (ambient tick s).cpu)
      (tail : FramedSchedule base env hardware ambient (tick + 1) next obs out) :
      FramedSchedule base env hardware ambient tick s
        (instructionObservation op (ambient tick s).cpu :: obs) out

theorem FramedSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)}
    {hardware : Instr → FramedCPU → FramedCPU → Prop} {ambient : Nat → FramedCPU → FramedCPU}
    {tick s obs out} (path : FramedSchedule base env hardware ambient tick s obs out)
    (frames : FrameScalarFPCR hardware) (ambientFrames : ∀ i st, (ambient i st).fpcr = st.fpcr) :
    out.fpcr = s.fpcr := by
  induction path with
  | nil => rfl
  | @step tick s next out obs routine op _ _ site _ effect _ _ ih =>
    exact ih.trans ((frames op _ _ (scalarOfFetch (linkedScalar base routine) site) effect).trans
      (ambientFrames tick s))

def framedStep (op : Instr) (s next : FramedCPU) : Prop :=
  next = ⟨execute op s.cpu, s.fpcr⟩

def framedAmbient {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (s : FramedCPU) : FramedCPU :=
  ⟨env.advance tick s.cpu, s.fpcr⟩

theorem scheduledFPCR {base : Word} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (path : LinkedSchedule (imageAt base) env tick s obs out) (fpcr : BitVec 32) :
    FramedSchedule base env framedStep (framedAmbient env) tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction path with
  | nil => exact .nil _ _
  | step _ running site fetched _ _ _ ih => exact .step rfl running site fetched rfl rfl ih

namespace secp256k1_point_affine

open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Address) where
  input : Crypto.Secp256k1.PointAffine.ARM64.Call base
  fpcr : BitVec 32

def framed : BorrowedNative where
  State := FramedCPU
  Event := InstructionObservation
  Call := Call
  Environment c := c.input.Environment
  Profile := fun _ => Unit
  scope c := specification.scope c.input
  accesses := specification.accesses
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := ScheduledResult c.input out.cpu ∧ out.fpcr = c.fpcr
  stepBound _ := 121067
  scheduled := fun {base} c env events out =>
    LinkedSchedule (imageAt base) env 0 c.input.cpu events out.cpu ∧
    FramedSchedule base env framedStep (framedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (imageAt base) env 0 c.input.cpu events out.cpu ∧
    FramedSchedule base env framedStep (framedAmbient env) 0 ⟨c.input.cpu, c.fpcr⟩ events out ∧
    cost = events.length
  samePublic a b := specification.samePublic a.input b.input

def requirements := framed.requirements

theorem equal : Stateless.Equal requirements := by
  have complete : specification.Complete := equal_of_extent.referenceAndSafety
  have timing : specification.Timing := equal_of_extent.instructionTiming
  refine framed.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, path, bound, result, allowed⟩ := complete c.input env
    have run : LinkedSchedule (imageAt base) env 0 c.input.cpu events out := path
    exact ⟨⟨out, c.fpcr⟩, events, ⟨run, scheduledFPCR run c.fpcr⟩, bound, ⟨result, rfl⟩, allowed⟩
  · intro base a b envA envB same _
    obtain ⟨x, y, obs, cost, first, second⟩ := timing a.input b.input envA envB same ()
    have lhs : LinkedSchedule (imageAt base) envA 0 a.input.cpu obs x := first.1
    have rhs : LinkedSchedule (imageAt base) envB 0 b.input.cpu obs y := second.1
    exact ⟨⟨x, a.fpcr⟩, ⟨y, b.fpcr⟩, obs, cost,
      ⟨lhs, scheduledFPCR lhs a.fpcr, first.2⟩, ⟨rhs, scheduledFPCR rhs b.fpcr, second.2⟩⟩
  · intro base c env profile events out cost run
    exact ⟨run.1, run.2.1⟩

end secp256k1_point_affine

end Crypto.Secp256k1.PointAffine.ARM64
#print axioms Crypto.Secp256k1.PointAffine.ARM64.secp256k1_point_affine.equal
