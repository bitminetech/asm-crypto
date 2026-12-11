import Proofs.Ed25519PointMul.ARM64FPCR
import Proofs.Ed25519PointMul.ARM64PairedLoop
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Mul.ARM64 (view_reg view_sp view_scoped restore_linked_path)

structure SamePublic {base : Word} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  scalar : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0
  point : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1
  result : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

theorem actualPaired {base : Word} {c d : Invocation base} (same : SamePublic c d)
    (envC : BorrowEnvironment (borrow base c.cpu) (fun _ => True))
    (envD : BorrowEnvironment (borrow base d.cpu) (fun _ => True)) :
    ∃ a b events, LinkedSchedule (image base) envC 0 c.cpu events a ∧
      LinkedSchedule (image base) envD 0 d.cpu events b := by
  obtain ⟨_, e, left, _, _, startC, _, roundsC, initialC, traceC, shapeC⟩ := serialResult c.clipped
  obtain ⟨_, f, right, _, _, startD, _, roundsD, initialD, traceD, shapeD⟩ := serialResult d.clipped
  have sp : c.clipped.cpu.sp = d.clipped.cpu.sp := by
    rw [show c.clipped.cpu.sp = c.cpu.sp from view_sp _ _,
      show d.clipped.cpu.sp = d.cpu.sp from view_sp _ _, same.stack]
  have reg (r : Reg) (h : c.cpu.readReg64 r = d.cpu.readReg64 r) :
      c.clipped.cpu.readReg64 r = d.clipped.cpu.readReg64 r :=
    (view_reg _ _ r).trans (h.trans (view_reg _ _ r).symm)
  have rounds := loopTraceEqual traceC traceD
    (by rw [initialC.stack, initialD.stack, sp])
    (by rw [initialC.scalar, initialD.scalar, reg .x0 same.scalar])
  have identical : e = f := by
    rw [shapeC, shapeD, rounds, c.clipped.entry, d.clipped.entry, sp, inputPoint, inputPoint,
      reg .x1 same.point, reg .x2 same.result, reg .lr same.link]
  have ownedC := left.borrowed_accesses (view_scoped (borrow base c.cpu) c.cpu.mem)
  have ownedD := right.borrowed_accesses (view_scoped (borrow base d.cpu) d.cpu.mem)
  obtain ⟨_, pathC, _, _⟩ := restore_linked_path left c.cpu rfl
  obtain ⟨_, pathD, _, _⟩ := restore_linked_path right d.cpu rfl
  obtain ⟨outC, scheduleC, _, _⟩ := pathC.scheduled_owned envC ownedC 0 c.cpu rfl (fun _ _ => rfl)
  obtain ⟨outD, scheduleD, _, _⟩ := pathD.scheduled_owned envD ownedD 0 d.cpu rfl (fun _ _ => rfl)
  exact ⟨outC, outD, e, scheduleC, identical ▸ scheduleD⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := fun {base} c => BorrowEnvironment (borrow base c.cpu) (fun _ => True)
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => borrow base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.accesses tick s trivial
  result := ActualResult
  stepBound := fun _ => 847701
  scheduled := fun {base} c env events out => LinkedSchedule (image base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    LinkedSchedule (image base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := SamePublic

namespace crypto_ed25519_point_mul

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨out, events, run, count, value, grants⟩ := actualResult c env
    exact ⟨out, events, run, count, value, fun e seen a ha => (List.mem_singleton.mp ha).symm ▸ grants e seen⟩
  · intro base c d envC envD same profile
    obtain ⟨outC, outD, events, runC, runD⟩ := actualPaired same envC envD
    exact ⟨outC, outD, events, (events.map profile).sum, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end crypto_ed25519_point_mul
end Crypto.Ed25519.PointMul.ARM64
