import Proofs.AES128CTR.X86PublicFragment
import Proofs.HMACSHA256.X86Frame
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (saveRegister popInstruction restoreSlot pop_step)
open Crypto.ARM64.Imported (DataAccess)

theorem push_public (slots : List (GPR × Nat)) {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (left : s.ms = none) (right : t.ms = none) :
    observations (slots.map fun (r, n) => ⟨.push .q (.reg r), n⟩) s =
      observations (slots.map fun (r, n) => ⟨.push .q (.reg r), n⟩) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons slot tail ih =>
    let op : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have run (u : Cpu) (live : u.ms = none) : step op u = saveRegister u slot := by
      rw [show op = _ from rfl, step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Size.bytes]
    have head : (s.rip, op, (ctrAccesses s op).getD []) = (t.rip, op, (ctrAccesses t op).getD []) := by
      change (s.rip, op, [(⟨true, s.regs.get .rsp - 8#64, 8⟩ : DataAccess)]) =
        (t.rip, op, [(⟨true, t.regs.get .rsp - 8#64, 8⟩ : DataAccess)])
      rw [pc, stack]
    have next := ih (s := saveRegister s slot) (t := saveRegister t slot)
      (congrArg (· + BitVec.ofNat 64 slot.2) pc) (by simp only [saveRegister, Regs.get_set_same, stack]) left right
    simp only [List.map_cons, observations]
    change (s.rip, op, (ctrAccesses s op).getD []) :: observations _ (step op s) =
      (t.rip, op, (ctrAccesses t op).getD []) :: observations _ (step op t)
    rw [run s left, run t right]
    exact congrArg₂ List.cons head next

theorem pop_public (slots : List (GPR × Nat)) (kept : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (left : s.ms = none) (right : t.ms = none) :
    observations (slots.map popInstruction ++ [⟨.ret, 1⟩]) s =
      observations (slots.map popInstruction ++ [⟨.ret, 1⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip, (⟨.ret, 1⟩ : Instr), [(⟨false, s.regs.get .rsp, 8⟩ : DataAccess)])] =
      [(t.rip, (⟨.ret, 1⟩ : Instr), [(⟨false, t.regs.get .rsp, 8⟩ : DataAccess)])]
    rw [pc, stack]
  | cons slot tail ih =>
    have head : (s.rip, popInstruction slot, (ctrAccesses s (popInstruction slot)).getD []) =
        (t.rip, popInstruction slot, (ctrAccesses t (popInstruction slot)).getD []) := by
      change (s.rip, popInstruction slot, [(⟨false, s.regs.get .rsp, 8⟩ : DataAccess)]) =
        (t.rip, popInstruction slot, [(⟨false, t.regs.get .rsp, 8⟩ : DataAccess)])
      rw [pc, stack]
    have separate := kept slot List.mem_cons_self
    have next := ih (fun i member => kept i (List.mem_cons_of_mem _ member)) (s := restoreSlot s slot) (t := restoreSlot t slot)
      (congrArg (· + BitVec.ofNat 64 slot.2) pc)
      (by simp only [restoreSlot, Regs.get_set_ne _ _ _ _ separate, Regs.get_set_same, stack]) left right
    simpa only [List.map_cons, List.cons_append, observations, pop_step _ _ left, pop_step _ _ right] using
      congrArg₂ List.cons head next

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots returnCode returnSlots run_save_registers release_step releaseFrame)
open Crypto.Poly1305.X86_64 (callerEnter)

set_option maxRecDepth 8192 in
theorem caller_enter_public (size : Val) (bytes : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (callerEnter size bytes) s = observations (callerEnter size bytes) t := by
  let saved : List Instr := saveSlots.map fun (r, n) => ⟨.push .q (.reg r), n⟩
  let reserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm size), bytes⟩
  have cursor (u : Cpu) (live : u.ms = none) : (execute saved u).rip = u.rip + 10#64 := by
    change (X86.run saved u).rip = _
    rw [show saved = _ from rfl, run_save_registers _ _ live]
    simp [saveSlots, saveRegister, BitVec.add_assoc]
  have tail : observations [reserve] (execute saved s) = observations [reserve] (execute saved t) := by
    change [((execute saved s).rip, reserve, [])] = [((execute saved t).rip, reserve, [])]
    rw [cursor s liveS, cursor t liveT, pc]
  change observations (saved ++ [reserve]) s = observations (saved ++ [reserve]) t
  rw [observations_append, observations_append, push_public saveSlots pc stack liveS liveT, tail]

theorem caller_return_public (size : Val) (bytes : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (returnCode size bytes) s = observations (returnCode size bytes) t := by
  let release : Instr := ⟨.bin .add .q (.reg .rsp) (.imm size), bytes⟩
  let left := step release s
  let right := step release t
  have head : observations [release] s = observations [release] t := by
    change [(s.rip, release, [])] = [(t.rip, release, [])]
    rw [pc]
  have stateS : left = releaseFrame s size bytes := release_step s size bytes liveS
  have stateT : right = releaseFrame t size bytes := release_step t size bytes liveT
  have cursor : left.rip = right.rip := by simp only [stateS, stateT, releaseFrame, pc]
  have sp : left.regs.get .rsp = right.regs.get .rsp := by
    simp only [stateS, stateT, releaseFrame, Regs.get_set_same, stack]
  have tail := pop_public returnSlots (by decide +kernel) cursor sp
    ((congrArg Cpu.ms stateS).trans liveS) ((congrArg Cpu.ms stateT).trans liveT)
  change observations ([release] ++ (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])) s =
    observations ([release] ++ (returnSlots.map popInstruction ++ [⟨.ret, 1⟩])) t
  rw [observations_append, observations_append]
  exact congrArg₂ List.append head tail

end Crypto.AES128CTR.X86_64
