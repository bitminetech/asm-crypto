import Proofs.KzgRecoverCellsAndKzgProofs.X86Start
import Proofs.KzgBatchImages.X86Trace
import Proofs.HMACSHA256.X86FrameTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.BatchImages.X86_64 (startCode captureArgs copies start_effect record rd)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents rangeEvents run_save_registers
  localAccesses rangeEvents_append)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move_effect
  move loadWord saveWord load_word_effect)
open Crypto.X86_64 (dataAccesses operandAccess)

private theorem pushes (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    rangeEvents (slots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) s =
      saveEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨r,n⟩ := item
    change (_,_,_) :: rangeEvents _ (X86.step ⟨.push .q (.reg r),n⟩ s) = _
    have pushed : X86.step ⟨.push .q (.reg r),n⟩ s = saveRegister s (r,n) := by
      rw [step_push_reg _ _ live]
      simp [saveRegister,Cpu.getReg,Size.bytes]
    rw [pushed,ih (saveRegister s (r,n)) live]
    simp only [saveRegister,saveEvents,Regs.get_set_same]
    rfl

private def adjust : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 40),4⟩

private theorem save (s : Cpu) (live : s.ms = none) :
    rangeEvents (callerEnter 40 4) s =
      saveEvents s.rip (s.regs.get .rsp) saveSlots ++ [(s.rip + 10#64,adjust,[])] := by
  have eq : callerEnter 40 4 =
      saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩) ++ [adjust] := rfl
  rw [eq,rangeEvents_append,pushes _ _ live,run_save_registers _ _ live]
  have pc : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  simp only [rangeEvents,pc]
  rfl

private theorem captured (s : Cpu) (live : s.ms = none) :
    rangeEvents (captureArgs .recover) s = record s.rip (captureArgs .recover)
      [[],[],[],[],[],[]] := by
  simp only [captureArgs,copies,rangeEvents,record]
  rw [move_effect _ .rbx _ live,move_effect _ .rbp _ (by exact live),
    move_effect _ .r12 _ (by exact live),move_effect _ .r13 _ (by exact live),
    move_effect _ .r14 _ (by exact live)]
  rfl

variable {l : Layout} {v : Input} {s t : Cpu}

theorem Entry.startTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents (startCode .recover) s = rangeEvents (startCode .recover) t := by
  change rangeEvents (callerEnter 40 4 ++ captureArgs .recover) s =
    rangeEvents (callerEnter 40 4 ++ captureArgs .recover) t
  obtain ⟨ls,ps,rs,_⟩ := entered_caller_state s 40 4
  obtain ⟨lt,pt,rt,_⟩ := entered_caller_state t 40 4
  have entered (u : Cpu) (ok : u.ms = none) :
      X86.run (callerEnter 40 4) u = Crypto.Poly1305.X86_64.enteredCaller u 40 4 :=
    caller_enter_execution _ _ _ ok
  rw [rangeEvents_append,rangeEvents_append,save s h.live,save t g.live,
    entered s h.live,entered t g.live,
    captured _ (ls.trans h.live),captured _ (lt.trans g.live),ps,pt,pc,sp]

#print axioms Entry.startTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance
