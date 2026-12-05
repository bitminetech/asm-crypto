import Proofs.KzgRootsOfUnity.ARMShifts
import Proofs.KzgFrInverse.ARMRegisters

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution test_bit_step)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame instruction_register_frame preservesRegisters)
open Crypto.Poly1305.ARM64 (routineImage decodeAt call_state)

def platformRegister (i : Nat) : Bool := i == 18

private def extraKeeps : Instr → Bool
  | .bl _ | .tbz .. => true
  | .dataProc2 .W64 .LSLV d _ _ | .dataProc2 .W64 .LSRV d _ _ => decide (d ≠ .x18)
  | _ => false

private def keeps (op : Instr) : Bool := preservesRegisters platformRegister op || extraKeeps op

private theorem platform_index (r : BitVec 5) (hold : platformRegister r.toNat = true) : r = 18#5 :=
  BitVec.eq_of_toNat_eq (beq_iff_eq.mp hold)

private theorem safe_shift_register (s : State) (destination : Reg) (word : Word) (safe : destination ≠ .x18) :
    RegisterFrame platformRegister s (s.writeReg64 destination word).advancePC := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r hold
  rw [platform_index _ hold]
  cases destination with
  | xzr | sp => rfl
  | gpr d =>
    have diff : (18#5 : BitVec 5) ≠ d := fun same => safe (congrArg Reg.gpr same.symm)
    simp (config := {decide := true}) [State.readReg64, State.writeReg64, State.advancePC, RegFile.read,
      RegFile.write, diff]
    split <;> simp_all

private theorem keep_frame (op : Instr) (safe : keeps op = true) (s : State) :
    RegisterFrame platformRegister s (execute op s) := by
  simp only [keeps, Bool.or_eq_true] at safe
  rcases safe with plain | extra
  · exact instruction_register_frame _ _ _ plain
  · cases op <;> simp only [extraKeeps, Bool.false_eq_true] at extra
    case bl displacement =>
      rw [call_state]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r hold
      rw [platform_index r hold]
      rfl
    case tbz width nonzero source bit offset =>
      rw [test_bit_step]
      split <;> exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    case dataProc2 width op destination source count =>
      cases width <;> cases op <;> simp only [extraKeeps, Bool.false_eq_true, decide_eq_true_eq] at extra
      all_goals
        apply safe_shift_register
        exact extra

private def bytes : Code → List (Array UInt8)
  | .roots => arm64Instructions
  | .fromU64 => Crypto.Kzg.FrFromU64.arm64Instructions
  | .inverse => Crypto.Kzg.FrInverse.arm64InverseInstructions
  | .power => Crypto.Kzg.FrInverse.arm64PowerInstructions
  | .multiply => Crypto.Kzg.FrMul.arm64Instructions

private def location (base : Word) : Code → Word
  | .roots => base
  | .fromU64 => fromU64Base base
  | .inverse => powerAnchor base
  | .power => powerBase base
  | .multiply => multiplyBase base

private def width : Code → Nat
  | .roots => 240
  | .fromU64 => 88
  | .inverse => 64
  | .power => 236
  | .multiply => 872

private theorem image_shape (base : Word) (routine : Code) :
    imageAt base routine = routineImage (bytes routine) (location base routine) := by
  cases routine <;> rfl

private theorem any_offset {img : Program} {p : Word} {op : Instr} (fetched : img.fetch p = some op) :
    (p - img.base).toNat < img.code.length := by
  by_contra! outside
  unfold Program.fetch Program.readWordOff at fetched
  have absent : img.code.drop (p - img.base).toNat = [] := List.drop_of_length_le outside
  simp only [absent] at fetched
  split at fetched <;> simp at fetched

private theorem to_zero_base (code : List (Array UInt8)) (base : Word) (off : Nat) :
    ((routineImage code base).readWordOff off).bind Arm64.decode = decodeAt (routineImage code) off := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem code_keeps (routine : Code) (off : Fin (width routine)) :
    (decodeAt (routineImage (bytes routine)) off.val).all keeps = true := by
  cases routine
  · exact (show ∀ i : Fin 240, (decodeAt (routineImage arm64Instructions) i.val).all keeps = true by decide +kernel) off
  · exact (show ∀ i : Fin 88, (decodeAt (routineImage Crypto.Kzg.FrFromU64.arm64Instructions) i.val).all keeps = true by decide +kernel) off
  · exact (show ∀ i : Fin 64, (decodeAt (routineImage Crypto.Kzg.FrInverse.arm64InverseInstructions) i.val).all keeps = true by decide +kernel) off
  · exact (show ∀ i : Fin 236, (decodeAt (routineImage Crypto.Kzg.FrInverse.arm64PowerInstructions) i.val).all keeps = true by decide +kernel) off
  · exact (show ∀ i : Fin 872, (decodeAt (routineImage Crypto.Kzg.FrMul.arm64Instructions) i.val).all keeps = true by decide +kernel) off

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private theorem image_keeps {base p : Word} {routine : Code} {op : Instr}
    (fetched : (imageAt base routine).fetch p = some op) : keeps op = true := by
  rw [image_shape] at fetched
  have fit := any_offset fetched
  have actualWidth : (routineImage (bytes routine) (location base routine)).code.length = width routine := by
    cases routine <;> rfl
  have codeBase : (routineImage (bytes routine) (location base routine)).base = location base routine := rfl
  rw [actualWidth, codeBase] at fit
  unfold Program.fetch at fetched
  split at fetched
  · contradiction
  · rw [codeBase, to_zero_base] at fetched
    have valid := code_keeps routine ⟨(p - location base routine).toNat, fit⟩
    change (decodeAt (routineImage (bytes routine)) (p - location base routine).toNat).all keeps = true at valid
    simpa only [fetched, Option.all] using valid

theorem path_preserves_platform {base : Word} {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events out) : RegisterFrame platformRegister s out := by
  induction path with
  | nil => exact RegisterFrame.refl _ _
  | step _ _ site _ _ ih => exact (keep_frame _ (image_keeps site) _).trans ih

end Crypto.Kzg.RootsOfUnity.ARM64
