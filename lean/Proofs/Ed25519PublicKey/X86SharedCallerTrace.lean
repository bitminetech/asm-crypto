import Proofs.BlsFpNeg.X86Forms
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister run_save_registers returnCode returnSlots
  popInstruction restoreSlot releaseFrame release_step pop_step)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution enteredCaller)

def observeScalarCode : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (localAccesses s i).getD []) :: observeScalarCode tail (step i s)

private theorem pushes_public (slots : List (GPR × Nat)) {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    observeScalarCode (slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) s =
      observeScalarCode (slots.map fun (r, len) => ⟨.push .q (.reg r), len⟩) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons a rest ih =>
    let instr : Instr := ⟨.push .q (.reg a.1), a.2⟩
    have stepS : step instr s = saveRegister s a := run_save_registers [a] s liveS
    have stepT : step instr t = saveRegister t a := run_save_registers [a] t liveT
    have afterSP : (saveRegister s a).regs.get .rsp = (saveRegister t a).regs.get .rsp := by
      simp only [saveRegister, Regs.get_set_same, sp]
    have afterPC : (saveRegister s a).rip = (saveRegister t a).rip := congrArg (· + BitVec.ofNat 64 a.2) pc
    have next := ih afterPC afterSP liveS liveT
    change (s.rip, instr, [⟨true, s.regs.get .rsp - 8#64, 8⟩]) ::
        observeScalarCode _ (step instr s) =
      (t.rip, instr, [⟨true, t.regs.get .rsp - 8#64, 8⟩]) :: observeScalarCode _ (step instr t)
    rw [stepS, stepT, next, pc, sp]

private theorem observe_append (a b : List Instr) (s : Cpu) :
    observeScalarCode (a ++ b) s = observeScalarCode a s ++ observeScalarCode b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, observeScalarCode, ih, run, List.foldl_cons]

theorem callerEnter_tracePublic (frame : Val) (len : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    observeScalarCode (callerEnter frame len) s = observeScalarCode (callerEnter frame len) t := by
  have push := pushes_public saveSlots pc sp liveS liveT
  rw [callerEnter, observe_append, observe_append, push]
  have savedPC (u : Cpu) (live : u.ms = none) :
      (run (saveSlots.map fun (r, n) => ⟨.push .q (.reg r), n⟩) u).rip = u.rip + 10#64 := by
    rw [show run (saveSlots.map fun (r, n) => ⟨.push .q (.reg r), n⟩) u = saveSlots.foldl saveRegister u
      from run_save_registers saveSlots u live]
    simp only [saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, BitVec.add_assoc]
    rfl
  have saved := (savedPC s liveS).trans ((congrArg (· + 10#64) pc).trans (savedPC t liveT).symm)
  change _ ++ ([((run _ s).rip, ⟨.bin .sub .q (.reg .rsp) (.imm frame), len⟩, [])] : List Event) =
    _ ++ ([((run _ t).rip, ⟨.bin .sub .q (.reg .rsp) (.imm frame), len⟩, [])] : List Event)
  rw [saved]

private theorem pops_public (slots : List (GPR × Nat)) {s t : Cpu}
    (safe : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    observeScalarCode (slots.map popInstruction ++ [⟨.ret, 1⟩]) s =
      observeScalarCode (slots.map popInstruction ++ [⟨.ret, 1⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change ([(s.rip, ⟨.ret, 1⟩, [⟨false, s.regs.get .rsp, 8⟩])] : List Event) =
      [(t.rip, ⟨.ret, 1⟩, [⟨false, t.regs.get .rsp, 8⟩])]
    rw [pc, sp]
  | cons a rest ih =>
    have kept (u : Cpu) : (restoreSlot u a).regs.get .rsp = u.regs.get .rsp + 8#64 := by
      simp only [restoreSlot, Regs.get_set_ne _ _ _ _ (safe a (by simp)), Regs.get_set_same]
    have afterSP := (kept s).trans ((congrArg (· + 8#64) sp).trans (kept t).symm)
    have afterPC : (restoreSlot s a).rip = (restoreSlot t a).rip := congrArg (· + BitVec.ofNat 64 a.2) pc
    have next := ih (fun slot h => safe slot (List.mem_cons_of_mem _ h)) afterPC afterSP liveS liveT
    change (s.rip, popInstruction a, [⟨false, s.regs.get .rsp, 8⟩]) ::
        observeScalarCode _ (step (popInstruction a) s) =
      (t.rip, popInstruction a, [⟨false, t.regs.get .rsp, 8⟩]) ::
        observeScalarCode _ (step (popInstruction a) t)
    rw [pop_step _ _ liveS, pop_step _ _ liveT]
    exact congrArg₂ List.cons (by rw [pc, sp]) next

theorem callerReturn_tracePublic (frame : Val) (len : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    observeScalarCode (returnCode frame len) s = observeScalarCode (returnCode frame len) t := by
  let instr : Instr := ⟨.bin .add .q (.reg .rsp) (.imm frame), len⟩
  have releasedPC : (releaseFrame s frame len).rip = (releaseFrame t frame len).rip :=
    congrArg (· + BitVec.ofNat 64 len) pc
  have releasedSP : (releaseFrame s frame len).regs.get .rsp = (releaseFrame t frame len).regs.get .rsp := by
    simp only [releaseFrame, Regs.get_set_same, sp]
  have safe : ∀ slot ∈ returnSlots, slot.1 ≠ .rsp := by
    intro slot member
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> rw [h] <;> decide
  have same := pops_public returnSlots safe releasedPC releasedSP liveS liveT
  change (s.rip, instr, []) :: observeScalarCode _ (step instr s) =
    (t.rip, instr, []) :: observeScalarCode _ (step instr t)
  rw [release_step _ _ _ liveS, release_step _ _ _ liveT]
  exact congrArg₂ List.cons (by rw [pc]) same

end Crypto.Ed25519.PublicKey.X86_64
