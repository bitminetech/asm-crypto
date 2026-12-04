import Proofs.AES128CTR.ARM64Linked
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (CPUProjection InstructionObservation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)

def platformReserved (r : Nat) : Bool := r == 18

private def platformInstruction (i : Arm64.Instr) : Bool :=
  match i with
  | .bl _ => true
  | _ => preservesRegisters platformReserved i

private def decodeWord : List (BitVec 8) → Option Arm64.Instr
  | a :: b :: c :: d :: _ => Arm64.decode (d ++ c ++ b ++ a)
  | _ => none

private def platformCode : List (BitVec 8) → Bool
  | a :: b :: c :: d :: rest => (decodeWord (a :: b :: c :: d :: rest)).all platformInstruction && platformCode rest
  | _ => true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
private theorem platform_images (r : CtrRoutine) : platformCode (r.program 0#64).code = true := by
  cases r <;> decide +kernel

private theorem platform_code_drop (bytes : List (BitVec 8)) (n : Nat) (checked : platformCode bytes = true) :
    (decodeWord (bytes.drop (4 * n))).all platformInstruction = true := by
  induction n generalizing bytes with
  | zero =>
    match bytes with
    | a :: b :: c :: d :: rest => exact (Bool.and_eq_true_iff.mp checked).1
    | [] | [_] | [_, _] | [_, _, _] => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (4 * n) 4, ← List.drop_drop]
    apply ih
    match bytes with
    | a :: b :: c :: d :: rest => exact (Bool.and_eq_true_iff.mp checked).2
    | [] | [_] | [_, _] | [_, _, _] => rfl

private theorem platform_fetch {r : CtrRoutine} {base pc : BitVec 64} {i : Arm64.Instr}
    (fetched : (r.program base).fetch pc = some i) : platformInstruction i = true := by
  let off := (pc - r.address base).toNat
  let bytes := (r.program 0#64).code
  change ((if off % 4 ≠ 0 then none else match bytes.drop off with
    | a :: b :: c :: d :: _ => some (d ++ c ++ b ++ a)
    | _ => none).bind Arm64.decode) = some i at fetched
  have aligned : off % 4 = 0 := by
    by_contra h
    simp only [if_pos h, Option.bind_none, reduceCtorEq] at fetched
  rw [if_neg (not_not_intro aligned)] at fetched
  have decoded : decodeWord (bytes.drop off) = some i := by
    revert fetched
    cases bytes.drop off with
    | nil => simp [decodeWord]
    | cons a rest =>
      cases rest with
      | nil => simp [decodeWord]
      | cons b rest =>
        cases rest with
        | nil => simp [decodeWord]
        | cons c rest => cases rest <;> simp [decodeWord]
  have safe := platform_code_drop bytes (off / 4) (platform_images r)
  rw [show 4 * (off / 4) = off by omega, decoded] at safe
  exact safe

theorem CtrNativeRun.keeps_platform {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (run : CtrNativeRun base s events out) : RegisterFrame platformReserved s out := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step s out op routine events allowed _ expected _ _ ih =>
    have frame : RegisterFrame platformReserved s (execute op s) := by
      have valid := platform_fetch expected
      cases op <;> simp only [platformInstruction] at valid
      all_goals try exact instruction_register_frame _ s _ valid
      rw [call_state]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r kept
      have which : r = 18#5 := by
        apply BitVec.eq_of_toNat_eq
        simpa [platformReserved, beq_iff_eq] using kept
      subst r
      rfl
    exact frame.trans ih

theorem RegisterFrame.of_projection {keep : Nat → Bool} {s serial actual : Arm64.State}
    (frame : RegisterFrame keep s serial) (projection : CPUProjection serial = CPUProjection actual) :
    RegisterFrame keep s actual := by
  refine ⟨?_, (congrArg Arm64.State.vregs projection).symm.trans frame.vectors,
    (congrArg Arm64.State.fpsr projection).symm.trans frame.fpsr,
    (congrArg Arm64.State.tpidrEl0 projection).symm.trans frame.threadPointer⟩
  intro r held
  exact (congrArg (·.readReg64 (.gpr r)) projection).symm.trans (frame.regs r held)

end Crypto.AES128CTR.ARM64
