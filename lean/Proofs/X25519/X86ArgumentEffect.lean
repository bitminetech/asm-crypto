import Proofs.X25519.X86Arguments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (lea_word_effect step_mov)

theorem load_address (s : Cpu) (index : Nat) (slot : Slot) (live : s.ms = none) :
    step (loadAddress index slot) s =
      {s with
        regs := s.regs.set (argumentRegister index) (s.regs.get .rsp + BitVec.ofNat 64 slot.offset)
        rip := s.rip + BitVec.ofNat 64 (if slot.offset < 128 then 5 else 8)} :=
  lea_word_effect s (argumentRegister index) .rsp (BitVec.ofNat 64 slot.offset) _ live

theorem setup_mask (s : Cpu) (live : s.ms = none) :
    step setupMask s = {s with regs := s.regs.set .rdx (s.regs.get .rbx), rip := s.rip + 3} := by
  have full (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes
  simp [setupMask, step_mov, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, full]

structure ArgumentEffect (description : Arguments) (s out : Cpu) : Prop where
  pointers : ∀ index slot, description.localSlots[index]? = some slot →
    out.regs.get (argumentRegister index) = s.regs.get .rsp + BitVec.ofNat 64 slot.offset
  mask : description.swapMask = true → out.regs.get .rdx = s.regs.get .rbx
  stack : out.regs.get .rsp = s.regs.get .rsp
  memory : out.mem = s.mem
  live : out.ms = none
  pc : out.rip = s.rip + BitVec.ofNat 64 (codeLength (prepare description))

private theorem prepared_arguments (desc : Arguments) (shape : ArgumentShape desc) (s : Cpu)
    (live : s.ms = none) : ArgumentEffect desc s (execute (prepare desc) s) := by
  cases shape with
  | @two routine left right =>
    have code : prepare ⟨routine, [left, right], false⟩ = [loadAddress 0 left, loadAddress 1 right] := rfl
    refine ⟨?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro index slot atSlot
      match index with
      | 0 | 1 =>
        simp at atSlot
        subst slot
        simp (config := {decide := true}) [code, execute, load_address, argumentRegister,
          Regs.get_set_ne, Regs.get_set_same, live]
      | _ + 2 => simp at atSlot
    all_goals simp (config := {decide := true}) [code, execute, load_address, argumentRegister,
      Regs.get_set_ne, live, codeLength, BitVec.add_assoc, ← BitVec.ofNat_add]
    all_goals simp [loadAddress, Nat.add_assoc]
  | @three routine left middle right =>
    have code : prepare ⟨routine, [left, middle, right], false⟩ =
      [loadAddress 0 left, loadAddress 1 middle, loadAddress 2 right] := rfl
    refine ⟨?_, by simp, ?_, ?_, ?_, ?_⟩
    · intro index slot atSlot
      match index with
      | 0 | 1 | 2 =>
        simp at atSlot
        subst slot
        simp (config := {decide := true}) [code, execute, load_address, argumentRegister,
          Regs.get_set_ne, Regs.get_set_same, live]
      | _ + 3 => simp at atSlot
    all_goals simp (config := {decide := true}) [code, execute, load_address, argumentRegister,
      Regs.get_set_ne, live, codeLength, BitVec.add_assoc, ← BitVec.ofNat_add]
    all_goals simp [loadAddress, Nat.add_assoc]
  | swap left right =>
    have code : prepare ⟨.cswap, [left, right], true⟩ =
      [loadAddress 0 left, loadAddress 1 right, setupMask] := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro index slot atSlot
      match index with
      | 0 | 1 =>
        simp at atSlot
        subst slot
        simp (config := {decide := true}) [code, execute, load_address, setup_mask, argumentRegister,
          Regs.get_set_ne, Regs.get_set_same, live]
      | _ + 2 => simp at atSlot
    · intro _
      simp (config := {decide := true}) [code, execute, load_address, setup_mask, argumentRegister,
        Regs.get_set_ne, Regs.get_set_same, live]
    all_goals simp (config := {decide := true}) [code, execute, load_address, setup_mask, argumentRegister,
      Regs.get_set_ne, live, codeLength, BitVec.add_assoc, ← BitVec.ofNat_add]
    all_goals simp [loadAddress, setupMask, Nat.add_assoc]

theorem prepared_keeps {desc : Arguments} (shape : ArgumentShape desc) (s : Cpu)
    (live : s.ms = none) (r : GPR) (away0 : r ≠ .rdi) (away1 : r ≠ .rsi) (away2 : r ≠ .rdx) :
    (execute (prepare desc) s).regs.get r = s.regs.get r := by
  cases shape with
  | @two routine left right =>
    have code : prepare ⟨routine, [left, right], false⟩ = [loadAddress 0 left, loadAddress 1 right] := rfl
    simp (config := {decide := true}) [code, execute, load_address, argumentRegister, Regs.get_set_ne,
      live, away0, away1, Ne.symm away0, Ne.symm away1]
  | @three routine left middle right =>
    have code : prepare ⟨routine, [left, middle, right], false⟩ =
      [loadAddress 0 left, loadAddress 1 middle, loadAddress 2 right] := rfl
    simp (config := {decide := true}) [code, execute, load_address, argumentRegister, Regs.get_set_ne,
      live, away0, away1, away2, Ne.symm away0, Ne.symm away1, Ne.symm away2]
  | swap left right =>
    have code : prepare ⟨.cswap, [left, right], true⟩ =
      [loadAddress 0 left, loadAddress 1 right, setupMask] := rfl
    simp (config := {decide := true}) [code, execute, load_address, setup_mask, argumentRegister, Regs.get_set_ne,
      live, away0, away1, away2, Ne.symm away0, Ne.symm away1, Ne.symm away2]

theorem site_argument_effect (i : Fin 24) (s : Cpu) (live : s.ms = none) :
    ArgumentEffect (argumentsAt i) s (execute (prepare (argumentsAt i)) s) :=
  prepared_arguments _ (arguments_shape i) s live

end Crypto.X25519.Ladder.X86_64
