import Proofs.KzgFrInverse.ARMSerial

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state routineImage decodeAt)
open Crypto.AES128CTR.ARM64 (RegisterFrame instruction_register_frame preservesRegisters)
open Crypto.HMACSHA256.ARM64 (savedRegister)

private def platformRegister (i : Nat) : Bool := i == 18

private def branchKeeps : Instr → Bool
  | .bl _ | .tbz .. => true
  | _ => false

private def keeps (op : Instr) : Bool :=
  preservesRegisters platformRegister op || (branchKeeps op || decide (op = shiftWord))

private theorem index_is_platform (r : BitVec 5) (hold : platformRegister r.toNat = true) : r = 18#5 :=
  BitVec.eq_of_toNat_eq (beq_iff_eq.mp hold)

private theorem keep_frame (op : Instr) (safe : keeps op = true) (s : State) :
    RegisterFrame platformRegister s (execute op s) := by
  simp only [keeps, Bool.or_eq_true, decide_eq_true_eq] at safe
  rcases safe with plain | branch | rfl
  · exact instruction_register_frame _ _ _ plain
  · cases op <;> simp only [branchKeeps, Bool.false_eq_true] at branch
    case bl displacement =>
      rw [call_state]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r hold
      rw [index_is_platform r hold]
      rfl
    case tbz width nonzero source bit offset =>
      rw [Crypto.ARM64.Linked.test_bit_step]
      split <;> exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
  · rw [shift_effect]
    refine ⟨?_, rfl, rfl, rfl⟩
    intro r hold
    rw [index_is_platform r hold]
    rfl

private def bytes : Image → List (Array UInt8)
  | .inverse => arm64InverseInstructions
  | .power => arm64PowerInstructions
  | .product => Crypto.Kzg.FrMul.arm64Instructions

private def location (base : Word) : Image → Word
  | .inverse => base
  | .power => powerBase base
  | .product => productBase base

private theorem image_shape (base : Word) (routine : Image) :
    imageAt base routine = routineImage (bytes routine) (location base routine) := by
  cases routine <;> rfl

private def width : Image → Nat
  | .inverse => 64
  | .power => 236
  | .product => 872

set_option maxRecDepth 8192 in
private theorem bytes_length (routine : Image) (base : Word) :
    (routineImage (bytes routine) base).code.length = width routine := by
  cases routine <;> rfl

private theorem code_base (routine : Image) (base : Word) :
    (routineImage (bytes routine) base).base = base := by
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
private theorem code_keeps (routine : Image) (off : Fin (width routine)) :
    (decodeAt (routineImage (bytes routine)) off.val).all keeps = true := by
  cases routine
  · exact (show ∀ i : Fin 64, (decodeAt (routineImage arm64InverseInstructions) i.val).all keeps = true by decide +kernel) off
  · exact (show ∀ i : Fin 236, (decodeAt (routineImage arm64PowerInstructions) i.val).all keeps = true by decide +kernel) off
  · exact (show ∀ i : Fin 872, (decodeAt (routineImage Crypto.Kzg.FrMul.arm64Instructions) i.val).all keeps = true by decide +kernel) off

theorem image_keeps {base p : Word} {routine : Image} {op : Instr}
    (fetched : (imageAt base routine).fetch p = some op) : keeps op = true := by
  rw [image_shape] at fetched
  have fit := any_offset fetched
  rw [bytes_length, code_base] at fit
  unfold Program.fetch at fetched
  split at fetched
  · contradiction
  · rw [code_base, to_zero_base] at fetched
    have valid := code_keeps routine ⟨(p - location base routine).toNat, fit⟩
    change (decodeAt (routineImage (bytes routine)) (p - location base routine).toNat).all keeps = true at valid
    simpa only [fetched, Option.all] using valid

theorem path_keeps {base : Word} {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events out) : RegisterFrame platformRegister s out := by
  induction path with
  | nil => exact RegisterFrame.refl _ _
  | step _ _ site _ _ ih => exact (keep_frame _ (image_keeps site) _).trans ih

private theorem nonvolatile_saved (s out : State)
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val))
    (guarded : out.readReg64 .x18 = s.readReg64 .x18) : nonvolatile out = nonvolatile s := by
  funext i
  obtain ⟨i, bound⟩ := i
  interval_cases i
  all_goals first | exact guarded | exact saved 0 | exact saved 1 | exact saved 2 | exact saved 3 |
    exact saved 4 | exact saved 5 | exact saved 6 | exact saved 7 | exact saved 8 | exact saved 9 |
    exact saved 10 | exact saved 11

theorem SerialResult.abi {base : Word} {c : Invocation base} {out : State} (h : SerialResult c out) :
    ModeledCPUABI c.cpu out := by
  obtain ⟨_, path⟩ := h.path
  have guarded := path_keeps path
  exact ⟨nonvolatile_saved _ _ h.saved (guarded.regs 18#5 rfl), h.stack, guarded.vectors, guarded.fpsr, guarded.threadPointer⟩

end Crypto.Kzg.FrInverse.ARM64
