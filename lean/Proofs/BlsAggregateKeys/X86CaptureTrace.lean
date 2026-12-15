import Proofs.BlsAggregateKeys.X86Prologue
namespace Crypto.BlsAggregateKeys.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView savedReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append callerEnter enteredCaller
  caller_enter_execution entered_caller_state callerStack caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (saveRegister returnSlots returnCode popInstruction pop_step restoreSlot
  releaseFrame release_step saveSlots pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory
  restored_stack_and_link restored_register restored_status restored_live)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)
set_option maxRecDepth 19000
set_option maxHeartbeats 2000000


open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved parentTrace observes_eq parent_trace_append)
open Crypto.Poly1305.X86_64 (move leaWord move_effect lea_word_effect)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
def enterPointers := [move .rbx .rdi, move .rbp .rsi, loadWord .r12 .rbx 8 4, loadWord .r13 .rbx 16 4]

private theorem push_public (slots : List (GPR × Nat)) (s t : Cpu)
    (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace (slots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) s =
      parentTrace (slots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons slot rest ih =>
    have effect (u : Cpu) (live : u.ms = none) :
        step ⟨.push .q (.reg slot.1),slot.2⟩ u = saveRegister u slot := by
      rw [step_push_reg _ _ live]
      simp [saveRegister,Cpu.getReg,Value.trunc_q,Size.bytes]
    have xp : (saveRegister s slot).rip = (saveRegister t slot).rip := by simp only [saveRegister,pc]
    have xs : (saveRegister s slot).regs.get .rsp = (saveRegister t slot).regs.get .rsp := by
      simp only [saveRegister,Regs.get_set_same,sp]
    have obs (u : Cpu) : Crypto.P256.PointMul.X86_64.observes u ⟨.push .q (.reg slot.1),slot.2⟩ =
        some [⟨true,u.regs.get .rsp-8#64,8⟩] := by rw [observes_eq]; rfl
    simp only [List.map_cons,parentTrace,obs,Option.getD_some,effect s ls,effect t lt,pc,sp,
      ih (saveRegister s slot) (saveRegister t slot) ls lt xp xs]

theorem initial_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (key : listBase s = listBase t) :
    parentTrace initial s = parentTrace initial t := by
  have args (u : Cpu) (live : u.ms = none) :
      parentTrace enterPointers u =
        [(u.rip,enterPointers[0]!,[]),(u.rip+3#64,enterPointers[1]!,[]),
          (u.rip+6#64,enterPointers[2]!,[⟨false,u.regs.get .rdi+8#64,8⟩]),
          (u.rip+10#64,enterPointers[3]!,[⟨false,u.regs.get .rdi+16#64,8⟩])] := by
    have rd (x : Cpu) (r : GPR) (o : Val) :
        Crypto.P256.PointMul.X86_64.observes x (loadWord r .rbx o 4) =
          some [⟨false,x.regs.get .rbx + o,8⟩] := by
      rw [observes_eq]
      simp [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,
        Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
    have mv (x : Cpu) (r q : GPR) : Crypto.P256.PointMul.X86_64.observes x (move r q) = some [] := rfl
    simp (config := {decide := true}) only [enterPointers,parentTrace,mv,rd,Option.getD_some,
      move_effect,load_word_effect,live,BitVec.add_assoc,Regs.get_set_ne,Regs.get_set_same]
    rfl
  have shape : initial = callerEnter 440#64 7 ++ enterPointers := rfl
  rw [shape,parent_trace_append,parent_trace_append,
    caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
  obtain ⟨sl,scp,sr,_⟩ := entered_caller_state s 440#64 7
  obtain ⟨tl,tcp,tr,_⟩ := entered_caller_state t 440#64 7
  rw [args _ (sl.trans ls),args _ (tl.trans lt),scp,tcp,pc]
  have k : (enteredCaller s 440#64 7).regs.get .rdi = (enteredCaller t 440#64 7).regs.get .rdi := by
    simp (config := {decide := true}) only [sr,tr,Regs.get_set_ne]
    exact key
  rw [k]
  apply congrArg (· ++ _)
  rw [callerEnter,parent_trace_append,parent_trace_append,push_public _ s t ls lt pc sp]
  have p (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = u.rip+10#64 := by
    change (X86.run (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  congr 1
  change [( (execute _ s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 440#64),7⟩ : Instr),([] : List DataAccess))] =
    [((execute _ t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 440#64),7⟩ : Instr),([] : List DataAccess))]
  rw [p s ls,p t lt,pc]

theorem capture_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (key : listBase s = listBase t) :
    parentTrace capture s = parentTrace capture t := by
  rw [capture_bytes,parent_trace_append,parent_trace_append,initial_public s t ls lt pc sp key]
  have a := initial_effect s ls
  have b := initial_effect t lt
  have test (u : Cpu) (l : u.ms = none) :
      parentTrace emptyGate u =
        [(u.rip,⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩,[]),
         (u.rip+3#64,⟨.jcc .e 529#64,6⟩,[])] := by
    simp only [emptyGate,parentTrace,count_test u l,countTested]
    rfl
  rw [test _ a.live,test _ b.live,a.pc,b.pc,pc]

end Crypto.BlsAggregateKeys.X86_64
