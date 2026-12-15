import Proofs.BlsSkToPk.X86Frame

namespace Crypto.BlsSkToPk.X86_64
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

def enterPointers := [move .rbx .rdi, move .rbp .rsi, move .rdi .rbx, leaWord .rsi .rsp 0 4]

private theorem push_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (safe : ∀ i < 8 * slots.length, ∀ j < 8, i % 8 = 0 →
      let p := s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j
      canonical p = true ∧ a.writable p) :
    DataGrants a (slots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot more ih =>
    let inst : Instr := ⟨.push .q (.reg slot.1), slot.2⟩
    have effect : step inst s = saveRegister s slot := by
      change step ⟨.push .q (.reg slot.1), slot.2⟩ s = _
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    change DataGrants a (inst :: _) s
    refine ⟨⟨[⟨true, s.regs.get .rsp - 8#64, 8⟩], rfl, ?_⟩, ?_⟩
    · intro access hit p inside
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j, hj, rfl⟩ := inside
      exact safe 0 (by simp) j hj rfl
    · rw [effect]
      apply ih (saveRegister s slot) (by exact live)
      intro i hi j hj aligned
      have next := safe (i + 8) (by simp; omega) j hj (by omega)
      simpa only [saveRegister, Regs.get_set_same, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm 8] using next

theorem capture_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p) :
    DataGrants a capture s := by
  rw [capture_bytes,data_grants_append,callerEnter,data_grants_append]
  refine ⟨⟨push_grants _ _ _ live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩,
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩
  intro i fits j byte aligned
  change i < 48 at fits
  have tight : i ≤ 40 := by omega
  have address : s.regs.get .rsp-BitVec.ofNat 64 (i+8)+BitVec.ofNat 64 j =
      (entrySaved s).base+BitVec.ofNat 64 (40 - i + j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [entrySaved,savedBase,BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod]
    omega
  rw [address]
  apply write
  exact caller_region_contains_offset _ valid _ (by change 40 - i + j < 48; omega)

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

theorem capture_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace capture s = parentTrace capture t := by
  have args (u : Cpu) (live : u.ms = none) :
      parentTrace enterPointers u =
        [(u.rip,enterPointers[0]!,[]),(u.rip+3#64,enterPointers[1]!,[]),
          (u.rip+6#64,enterPointers[2]!,[]),(u.rip+9#64,enterPointers[3]!,[])] := by
    simp (config := {decide := true}) [enterPointers,parentTrace,observes_eq,move_effect,lea_word_effect,
      live,BitVec.add_assoc]
    repeat first | constructor | rfl
  have shape : capture = callerEnter 328#64 7 ++ enterPointers := capture_bytes
  rw [shape,parent_trace_append,parent_trace_append,
    caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
  obtain ⟨sl,scp,_,_⟩ := entered_caller_state s 328#64 7
  obtain ⟨tl,tcp,_,_⟩ := entered_caller_state t 328#64 7
  rw [args _ (sl.trans ls),args _ (tl.trans lt),scp,tcp,pc]
  congr 1
  rw [callerEnter,parent_trace_append,parent_trace_append,push_public _ s t ls lt pc sp]
  have p (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = u.rip+10#64 := by
    change (X86.run (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  congr 1
  change [( (execute _ s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 328#64),7⟩ : Instr),([] : List DataAccess))] =
    [((execute _ t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 328#64),7⟩ : Instr),([] : List DataAccess))]
  rw [p s ls,p t lt,pc]

end Crypto.BlsSkToPk.X86_64
