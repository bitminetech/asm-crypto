import Proofs.KzgCellChallenge.ARMGate
import Proofs.KzgCellChallenge.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.CellChallenge.ARM64.Qualified
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (decoded_register_frame RegisterFrame nativeSaved)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem savedRegister writeWords)

-- Reconstruct the pre-save register file for the existing transcript lemmas.
-- The execution itself has already saved the registers before the check.
def normalized (s : State) : State :=
  let t := checked s
  {t with regs := t.regs.write 29#5 (s.readReg64 .x29), sp := s.sp, mem := s.mem, pc := s.pc + 64#64}

theorem normalized_regs (s : State) : RegisterFrame nativeSaved s (normalized s) := by
  have a : RegisterFrame nativeSaved (framed s) (checked s) :=
    decoded_register_frame nativeSaved checkOps (framed s) (by decide +kernel)
  refine ⟨?_, a.vectors, a.fpsr, a.threadPointer⟩
  intro r kept
  have eq := a.regs r kept
  by_cases fp : r = 29#5
  · subst r; rfl
  have nz : (r == 31#5) = false := by
    simp only [nativeSaved, decide_eq_true_eq] at kept
    exact beq_eq_false_iff_ne.mpr (by intro bad; subst r; exact (by decide : ¬(18 ≤ (31#5).toNat ∧ (31#5).toNat ≤ 30)) kept)
  change (if r == 31#5 then 0#64 else if r = 29#5 then s.readReg64 .x29 else (checked s).regs.regs r) = _
  simp only [nz, Bool.false_eq_true, if_false, fp]
  simpa only [framed, enteredState, State.readReg64, State.setPC, State.writeReg64,
    State.setMem, Arm64.Reg.x29, Arm64.RegFile.read, Arm64.RegFile.write, nz,
    show (29#5 == 31#5) = false from rfl, Bool.false_eq_true, if_false, fp] using eq

private theorem saved (s : State) (i : Fin 12) :
    (normalized s).readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
  have witness : ∀ j : Fin 12, ∃ k : Fin 13,
      savedRegister j.val = .gpr (BitVec.ofNat 5 (18 + k.val)) := by decide +kernel
  obtain ⟨j, h⟩ := witness i
  rw [h]
  exact (normalized_regs s).regs _ ((by decide +kernel :
    ∀ j : Fin 13, nativeSaved (BitVec.ofNat 5 (18 + j.val)).toNat = true) j)

theorem normalized_frame (s : State) : frameMem (normalized s) 96#64 = frameMem s 96#64 := by
  have eq (n : Nat) (bound : n ≤ 12) :
      writeWords s.mem (s.sp - 96#64) (fun j => (normalized s).readReg64 (savedRegister j)) n =
      writeWords s.mem (s.sp - 96#64) (fun j => s.readReg64 (savedRegister j)) n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [writeWords, writeWords, ih (by omega), show (normalized s).readReg64 (savedRegister k) =
        s.readReg64 (savedRegister k) from saved s ⟨k, bound⟩]
  exact eq 12 (by decide)

theorem normalized_check (s : State) (h : EntryGrants s)
    (enough : (required s).toNat ≤ (s.mem.read64 (s.readReg64 .x1)).toNat) :
    framed (normalized s) = checked s := by
  have a := after_check s h
  have pc := a.1
  rw [if_pos enough] at pc
  have st := a.2.2.2.2.1
  have mem := a.2.2.2.2.2.1
  have regs : ((checked s).regs.write 29#5 (s.readReg64 .x29)).write 29#5 (s.sp - 96#64) =
      (checked s).regs := by
    have preserved := decoded_register_frame nativeSaved checkOps (framed s) (by decide +kernel)
    have fp : (checked s).regs.regs 29#5 = s.sp - 96#64 := preserved.regs 29#5 (by decide)
    apply congrArg Arm64.RegFile.mk
    funext i
    by_cases same : i = 29#5
    · subst i; exact fp.symm
    · simp [Arm64.RegFile.write, same]
  rw [← st] at regs
  unfold framed enteredState
  rw [normalized_frame]
  simp only [normalized, State.setMem, State.writeReg64, State.setPC, Arm64.Reg.x29,
    show (29#5 == 31#5) = false from rfl, Bool.false_eq_true, if_false, regs, BitVec.add_assoc,
    show (64#64 + 28#64) = 92#64 from rfl, ← st, ← mem, ← pc] <;> rw [regs]

#print axioms normalized_check
end Crypto.Kzg.CellChallenge.ARM64.Qualified
