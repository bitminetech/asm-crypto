import Proofs.X25519.CallArguments
import Proofs.X25519.RISCV64SailStep

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def loadAddress (index : Nat) (slot : Slot) : Op :=
  scalar (.addi (BitVec.ofNat 5 (10 + index)) 2 (BitVec.ofNat 64 slot.offset)) 2

def setupMask : Op := scalar (.add 12 0 9) 2

def prepare (a : Arguments) : List Op :=
  let addresses := a.localSlots.zipIdx.map (fun (slot, i) => loadAddress i slot)
  let ordered := if a.localSlots.length = 2 ∧ a.routine = .mulA24 then addresses.reverse else addresses
  ordered ++ if a.swapMask then [setupMask] else []

private theorem site_count : callSites.length = 24 := by decide +kernel

def callOffset (site : Fin 24) : Nat := (callSites[site.val]'(by simpa only [site_count] using site.isLt)).1

def prepareOffset (site : Fin 24) : Nat := callOffset site - 2 * (prepare (argumentsAt site)).length

def disp (i : Fin 24) : BitVec 64 :=
  BitVec.ofNat 64 (routineOffset (argumentsAt i).routine) - BitVec.ofNat 64 (callOffset i)

def callOp (i : Fin 24) : Op := .core (Crypto.AES128CTR.RISCV64.aesCall (disp i))

def validate (i : Fin 24) : Bool :=
  let expected := prepare (argumentsAt i)
  let first := prepareOffset i
  let decodedArgs := (List.range expected.length).map fun j => decodeAt (first + 2 * j)
  decodedArgs == expected.map some && decodeAt (callOffset i) == some (callOp i)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem exact_arguments (i : Fin 24) : validate i = true := by
  have checked : ∀ i : Fin 24, validate i = true := by decide +kernel
  exact checked i

theorem call_transfer (s : CPU) (base : BitVec 64) (i : Fin 24)
    (pc : s.pc = base + BitVec.ofNat 64 (callOffset i)) :
    let out := (callOp i).step s
    out.pc = base + BitVec.ofNat 64 (routineOffset (argumentsAt i).routine) ∧
      out.reg 1 = s.pc + 4 ∧ out.mem = s.mem := by
  change (s.pc + disp i = _ ∧ (s.put 1 (s.pc + 4)).reg 1 = _ ∧ s.mem = s.mem)
  refine ⟨?_, ?_, rfl⟩
  · rw [pc, BitVec.add_assoc, disp]
    set offset := BitVec.ofNat 64 (callOffset i)
    set target := BitVec.ofNat 64 (routineOffset (argumentsAt i).routine)
    have adjust : offset + (target - offset) = target :=
      calc
        _ = target + offset - offset := by
          rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
          ac_rfl
        _ = target := BitVec.add_sub_cancel target offset
    rw [adjust]
  · simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

def prepared (a : Arguments) (s : CPU) : CPU :=
  (prepare a).foldl (fun s op => op.step s) s

def argumentEffect (a : Arguments) (before after : CPU) : Prop :=
  (∀ index slot, a.localSlots[index]? = some slot →
    after.reg (BitVec.ofNat 5 (10 + index)) = before.reg 2 + BitVec.ofNat 64 slot.offset) ∧
    (a.swapMask = true → after.reg 12 = before.reg 9) ∧
    after.reg 2 = before.reg 2 ∧ after.mem = before.mem ∧
    after.pc = before.pc + BitVec.ofNat 64 (2 * (prepare a).length)

set_option maxHeartbeats 2500000 in
private theorem prepared_effect (a : Arguments) (shape : ArgumentShape a) (s : CPU) :
    argumentEffect a s (prepared a s) := by
  have localEffect (first second : Slot) (routine : Routine) (swap : Bool)
      (setup : (⟨routine, [first, second], swap⟩ : Arguments).swapMask = swap) :
      argumentEffect ⟨routine, [first, second], swap⟩ s
        (prepared ⟨routine, [first, second], swap⟩ s) := by
    cases routine <;> cases swap
    all_goals
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro index slot target
        match index with
        | 0 | 1 => (simp at target; subst slot; simp (config := {decide := true}) [prepared, prepare, loadAddress,
            setupMask, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
            Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
            Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance])
        | n + 2 => simp at target
      · intro mask
        simp_all (config := {decide := true}) [prepared, prepare, loadAddress, setupMask, scalar, Op.step,
          Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
          Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
          Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance]
      all_goals simp (config := {decide := true}) [prepared, prepare, loadAddress, setupMask, scalar, Op.step,
        Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
  cases shape with
  | two first second => exact localEffect first second _ false rfl
  | swap first second => exact localEffect first second .cswap true rfl
  | three first second third =>
    refine ⟨?_, by simp, ?_, ?_, ?_⟩
    · intro index slot target
      match index with
      | 0 | 1 | 2 => (simp at target; subst slot; simp (config := {decide := true}) [prepared, prepare, loadAddress,
          scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
          Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
          Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance])
      | n + 3 => simp at target
    all_goals simp (config := {decide := true}) [prepared, prepare, loadAddress, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

theorem site_argument_effect (i : Fin 24) (s : CPU) :
    argumentEffect (argumentsAt i) s (prepared (argumentsAt i) s) :=
  prepared_effect _ (arguments_shape i) _

end Crypto.X25519.Ladder.RISCV64
