import Proofs.KzgVerifyCellKzgProofBatch.X86Route
import Proofs.KzgBatchImages.X86Trace
import Proofs.HMACSHA256.X86FrameTrace

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance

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

private def adjust : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 200),7⟩

private theorem save (s : Cpu) (live : s.ms = none) :
    rangeEvents (callerEnter 200 7) s =
      saveEvents s.rip (s.regs.get .rsp) saveSlots ++ [(s.rip + 10#64,adjust,[])] := by
  have eq : callerEnter 200 7 =
      saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩) ++ [adjust] := rfl
  rw [eq,rangeEvents_append,pushes _ _ live,run_save_registers _ _ live]
  have pc : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  simp only [rangeEvents,pc]
  rfl

private theorem captured (s : Cpu) (live : s.ms = none) :
    rangeEvents (captureArgs .cell) s = record s.rip (captureArgs .cell)
      [[],[],[],[],[],[],[rd (s.regs.get .rsi + 16)],[⟨true,s.regs.get .rsp + 112,8⟩]] := by
  simp only [captureArgs,copies,rangeEvents,record,List.cons_append,List.nil_append]
  rw [move_effect _ .rbx _ live,move_effect _ .rbp _ (by exact live),
    move_effect _ .r12 _ (by exact live),move_effect _ .r13 _ (by exact live),
    move_effect _ .r14 _ (by exact live),move_effect _ .r15 _ (by exact live),
    load_word_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,move,loadWord,
    saveWord,fromReg,Ea.addr,Ea.offset,Size.bytes,rd,Regs.get_set_ne]

variable {l : Layout} {v : Input} {s t : Cpu}

theorem Entry.startTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents (startCode .cell) s = rangeEvents (startCode .cell) t := by
  have ptr := h.keys.trans g.keys.symm
  change rangeEvents (callerEnter 200 7 ++ captureArgs .cell) s =
    rangeEvents (callerEnter 200 7 ++ captureArgs .cell) t
  obtain ⟨ls,ps,rs,_⟩ := entered_caller_state s 200 7
  obtain ⟨lt,pt,rt,_⟩ := entered_caller_state t 200 7
  have entered (u : Cpu) (ok : u.ms = none) :
      X86.run (callerEnter 200 7) u = Crypto.Poly1305.X86_64.enteredCaller u 200 7 :=
    caller_enter_execution _ _ _ ok
  rw [rangeEvents_append,rangeEvents_append,save s h.live,save t g.live,
    entered s h.live,entered t g.live,
    captured _ (ls.trans h.live),captured _ (lt.trans g.live),ps,pt,rs,rt]
  simp (config := {decide := true}) [Regs.get_set_ne,pc,sp,ptr,Crypto.Poly1305.X86_64.callerStack]

#print axioms Entry.startTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
