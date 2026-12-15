import Proofs.BlsKeyCacheFill.X86EntryPath
namespace Crypto.BlsKeyCacheFill.X86_64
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
set_option maxHeartbeats 280000


open Crypto.BlsG1Mul.Standard.X86_64 (entrySaved parentTrace observes_eq parent_trace_append)
open Crypto.Poly1305.X86_64 (move leaWord move_effect lea_word_effect)

open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.X86_64 (byteView_read64)
open Crypto.BlsG1Mul.Standard.X86_64 (parent_trace_length)
def enterPointers := [move .rbx .rdi,loadWord .rbp .rsi 0 3,
  move .r12 .rcx,loadWord .rax .r12 24 5,move .r13 .rbp]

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
    (first : s.regs.get .rsi = t.regs.get .rsi) (cache : s.regs.get .rcx = t.regs.get .rcx) :
    parentTrace initial s = parentTrace initial t := by
  have args (u : Cpu) (live : u.ms = none) :
      parentTrace enterPointers u =
        [(u.rip,enterPointers[0]!,[]),(u.rip+3#64,enterPointers[1]!,[⟨false,u.regs.get .rsi+0,8⟩]),
          (u.rip+6#64,enterPointers[2]!,[]),(u.rip+9#64,enterPointers[3]!,[⟨false,u.regs.get .rcx+24#64,8⟩]),
          (u.rip+14#64,enterPointers[4]!,[])] := by
    have rd (x : Cpu) (r q : GPR) (o : Val) (n : Nat) :
        Crypto.P256.PointMul.X86_64.observes x (loadWord r q o n) =
          some [⟨false,x.regs.get q + o,8⟩] := by
      rw [observes_eq]
      simp [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,
        Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
    have mv (x : Cpu) (r q : GPR) : Crypto.P256.PointMul.X86_64.observes x (move r q) = some [] := rfl
    simp (config := {decide := true}) only [enterPointers,parentTrace,mv,rd,Option.getD_some,
      move_effect,load_word_effect,live,BitVec.add_zero,BitVec.add_assoc,Regs.get_set_ne,Regs.get_set_same]
    rfl
  have shape : initial = callerEnter 152#64 7 ++ enterPointers := rfl
  rw [shape,parent_trace_append,parent_trace_append,
    caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
  obtain ⟨sl,scp,sr,_⟩ := entered_caller_state s 152#64 7
  obtain ⟨tl,tcp,tr,_⟩ := entered_caller_state t 152#64 7
  rw [args _ (sl.trans ls),args _ (tl.trans lt),scp,tcp,pc]
  have k : (enteredCaller s 152#64 7).regs.get .rsi = (enteredCaller t 152#64 7).regs.get .rsi := by
    simp (config := {decide := true}) only [sr,tr,Regs.get_set_ne]
    exact first
  have c : (enteredCaller s 152#64 7).regs.get .rcx = (enteredCaller t 152#64 7).regs.get .rcx := by
    simp (config := {decide := true}) only [sr,tr,Regs.get_set_ne]
    exact cache
  rw [k,c]
  apply congrArg (· ++ _)
  rw [callerEnter,parent_trace_append,parent_trace_append,push_public _ s t ls lt pc sp]
  have p (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = u.rip+10#64 := by
    change (X86.run (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  congr 1
  change [( (execute _ s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 152#64),7⟩ : Instr),([] : List DataAccess))] =
    [((execute _ t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 152#64),7⟩ : Instr),([] : List DataAccess))]
  rw [p s ls,p t lt,pc]

variable {s t : Cpu}

theorem capture_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (eq : request s = request t) :
    parentTrace capture s = parentTrace capture t := by
  have first : s.regs.get .rsi = t.regs.get .rsi := congrArg (fun r => r.args.firstPtr) eq
  have cache : s.regs.get .rcx = t.regs.get .rcx := congrArg (fun r => r.args.cache) eq
  have count : s.regs.get .rdx = t.regs.get .rdx := congrArg (fun r => r.args.countPtr) eq
  rw [capture_bytes,parent_trace_append,parent_trace_append,initial_public s t ls lt pc sp first cache]
  have a := initial_effect s ls
  have b := initial_effect t lt
  have add (u : Cpu) (live : u.ms = none) :
      parentTrace sumGate u = [(u.rip,sumGate[0]!,[⟨false,u.regs.get .rdx,8⟩]),
        (u.rip+3#64,sumGate[1]!,[])] := by
    rw [bounds_bytes.1]
    simp only [parentTrace,observes_eq,add_effect _ live,summed]
    simp [Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  rw [add _ a.live,add _ b.live,a.pc,b.pc,pc,a.countPtr,b.countPtr,count]

theorem start_values (ls : s.ms = none) (intact : Request.read (savedMemory s) (args s) = request s) :
    (reserved s).regs.get .r13 = BitVec.ofNat 64 (request s).first ∧
    lengthAt (reserved s) = BitVec.ofNat 64 (request s).count ∧
    (reserved s).regs.get .rax = BitVec.ofNat 64 (request s).capacity := by
  have k : Initialized s (reserved s) := initial_effect s ls
  rw [k.bound,lengthAt,k.memory,k.countPtr,k.capacity,byteView_read64,byteView_read64,byteView_read64,←intact]
  simp [Request.read,args,savedMemory]

theorem begin_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (eq : request s = request t)
    (is : Request.read (savedMemory s) (args s) = request s)
    (it : Request.read (savedMemory t) (args t) = request t)
    (clip : canonical (s.rip+44#64) = true) (loop : canonical (s.rip+47#64) = true) :
    beginTrace s = beginTrace t := by
  obtain ⟨x,y,z⟩ := start_values ls is
  obtain ⟨u,v,w⟩ := start_values lt it
  have ca : carry s ↔ carry t := by unfold carry total;rw [x,y,u,v,eq]
  have wi : within s ↔ within t := by unfold within total;rw [x,y,z,u,v,w,eq]
  obtain ⟨a,h,f⟩ := capture_result s ls clip
  obtain ⟨d,k,g⟩ := capture_result t lt (by rw [←pc];exact clip)
  have site : (captured s).rip = (captured t).rip := by rw [a,d,pc];simp only [ca]
  have comp (l r : Cpu) (h : l.ms = none) (k : r.ms = none) (site : l.rip = r.rip) :
      parentTrace compareCount l = parentTrace compareCount r := by
    rw [bounds_bytes.2.1]
    simp only [parentTrace,cmp_effect _ _ _ h,cmp_effect _ _ _ k,site]
    rfl
  have compare := comp _ _ h k site
  have short (l r : Cpu) (p : l.rip = r.rip) : parentTrace clipEnd l = parentTrace clipEnd r := by
    rw [bounds_bytes.2.2.1]
    simp only [parentTrace,p]
    rfl
  rw [beginTrace,beginTrace,capture_public ls lt pc sp eq,compare]
  by_cases yes : carry s
  · rw [if_pos yes,if_pos (ca.mp yes),short _ _ site]
  · have no := mt ca.mpr yes
    rw [if_neg yes,if_neg no]
    rw [if_neg yes] at a
    have ps := (compare_result _ h (by rw [a,BitVec.add_assoc];exact loop)).2
    have pt := (compare_result _ k (by rw [←site,a,BitVec.add_assoc];exact loop)).2
    have joined : (counted s).rip = (counted t).rip := by
      rw [counted,counted,ps,pt,site];simp only [f,g,wi]
    simp only [short _ _ joined,wi]

theorem begin_bound (s : Cpu) : (beginTrace s).length ≤ 17 := by
  unfold beginTrace
  split <;> try split
  all_goals simp only [List.length_append,List.length_nil,parent_trace_length] <;> decide +kernel

end Crypto.BlsKeyCacheFill.X86_64
