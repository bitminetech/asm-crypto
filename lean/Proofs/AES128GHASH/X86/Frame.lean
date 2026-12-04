import Proofs.AES128GHASH.X86.Linked
import Proofs.ChaCha20.X86Round
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.X86Return

open AES128GHASH.Image

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers savedBase savedOffset returnCode
  restoredState return_run)

def frameEnter : List Instr :=
  saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩) ++ [⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩]

def frameReturn : List Instr := returnCode 24#64 4

theorem frame_bytes :
    ((x86_64.filter fun (off, _) => off < 0xe).map Prod.snd).mapM x86DecodeGhash = some frameEnter ∧
    ((x86_64.filter fun (off, _) => 0xe6 ≤ off).map Prod.snd).mapM x86DecodeGhash = some frameReturn :=
  by decide +kernel

private def pushed (s : Cpu) : Cpu := saveSlots.foldl saveRegister s

private theorem push_regs (s : Cpu) (r : GPR) (different : r ≠ .rsp) :
    (pushed s).regs.get r = s.regs.get r := by
  have stays (slots : List (GPR × Nat)) (initial : Cpu) :
      (slots.foldl saveRegister initial).regs.get r = initial.regs.get r := by
    induction slots generalizing initial with
    | nil => rfl
    | cons slot rest ih =>
      rw [List.foldl_cons, ih]
      exact Regs.get_set_ne _ _ _ _ different.symm
  exact stays saveSlots s

private theorem push_sp (s : Cpu) : (pushed s).regs.get .rsp = s.regs.get .rsp - 48#64 := by
  simp only [pushed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_same,
    BitVec.sub_sub]
  rfl

private theorem push_pc (s : Cpu) : (pushed s).rip = s.rip + 10#64 := by
  simp only [pushed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
  rfl

private theorem push_live (s : Cpu) : (pushed s).ms = s.ms :=
  Crypto.HMACSHA256.X86_64.entered_frame_live .key s

private theorem push_direction (s : Cpu) : (pushed s).flags.df = s.flags.df :=
  Crypto.HMACSHA256.X86_64.entered_frame_direction .key s

private theorem push_memory (s : Cpu) : (pushed s).mem = Crypto.HMACSHA256.X86_64.pushedMemory s 6 :=
  Crypto.HMACSHA256.X86_64.frame_saved_memory .key s

theorem frame_open (s : Cpu) (live : s.ms = none) :
    let out := execute frameEnter s
    out.regs.get .rsp = s.regs.get .rsp - 72#64 ∧ out.rip = s.rip + 14#64 ∧
      out.mem = (pushed s).mem ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
      ∀ r, r ≠ .rsp → out.regs.get r = s.regs.get r := by
  have saved : execute (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s = pushed s :=
    run_save_registers _ _ live
  have active : (pushed s).ms = none := (push_live s).trans live
  have execute_frame : execute frameEnter s = execute [⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩]
      (execute (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s) := by
    simp only [frameEnter, execute, List.foldl_append]
  dsimp only
  rw [execute_frame, saved]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_sub_reg_imm _ _ _ active]
  simp only [Value.writeView_q, Cpu.getReg, Value.trunc_q, Flags.subResult, Bool.false_eq_true, if_false]
  refine ⟨?_, ?_, by trivial, active, ?_, ?_⟩
  · rw [Regs.get_set_same, push_sp]
    change s.regs.get .rsp - 48#64 - 24#64 = _
    rw [BitVec.sub_sub]
    rfl
  · rw [push_pc, BitVec.add_assoc]
    rfl
  · exact push_direction s
  · intro r different
    rw [Regs.get_set_ne _ _ _ _ different.symm, push_regs _ _ different]

theorem frame_saved (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (execute frameEnter s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (Crypto.X86_64.savedReg i) := by
  rw [(frame_open s live).2.2.1]
  exact Crypto.HMACSHA256.X86_64.frame_saved_word .key s i

theorem frame_keeps_bytes (s : Cpu) (live : s.ms = none) (p : Val)
    (away : 48 ≤ (p - savedBase s).toNat) : (execute frameEnter s).mem.read p = s.mem.read p := by
  rw [(frame_open s live).2.2.1]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .key s p away

theorem frame_restoration (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + 72#64)) = true) :
    execute frameReturn s = restoredState s 24#64 4 := by
  have joined : s.regs.get .rsp + 24#64 + 48#64 = s.regs.get .rsp + 72#64 := by rw [BitVec.add_assoc]; rfl
  exact return_run s 24#64 4 live (by rwa [joined])

#print axioms frame_open
#print axioms frame_restoration
end AES128GHASH.X86_64
