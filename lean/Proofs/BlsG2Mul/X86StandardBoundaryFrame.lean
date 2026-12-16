import Proofs.BlsG2Mul.X86StandardEntry
import Proofs.BlsG2Mul.X86StandardInitTrace
import Proofs.Poly1305.X86CallerFrame
import Proofs.BlsG1Double.X86StandardReturn

namespace Crypto.BlsG2Mul.Standard.X86_64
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

private theorem pop_grants (a : Authority) (s : Cpu) (slots : List (GPR × Nat)) (live : s.ms = none)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp)
    (bytes : ∀ i < 8 * (slots.length + 1),
      canonical (s.regs.get .rsp + BitVec.ofNat 64 i) = true ∧ a.readable (s.regs.get .rsp + BitVec.ofNat 64 i)) :
    DataGrants a (slots.map popInstruction ++ [⟨.ret, 1⟩]) s := by
  have grant (a : Authority) (p : Val) (fits : ∀ i < 8, canonical (p + BitVec.ofNat 64 i) = true ∧ a.readable (p + BitVec.ofNat 64 i))
      (ev : DataAccess) (here : ev ∈ [⟨false, p, 8⟩]) (addr : Val) (hit : DataByte ev addr) :
      canonical addr = true ∧ (if ev.write then a.writable addr else a.readable addr) := by
    obtain rfl := List.mem_singleton.mp here
    obtain ⟨i, hi, rfl⟩ := hit
    exact fits i hi
  induction slots generalizing s with
  | nil =>
    exact ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simpa using hi))⟩, True.intro⟩
  | cons slot rest ih =>
    simp only [List.map_cons, List.cons_append, DataGrants]
    refine ⟨⟨_, rfl, grant a (s.regs.get .rsp) (fun i hi => bytes i (by simp; omega))⟩, ?_⟩
    rw [pop_step _ _ live]
    apply ih (restoreSlot s slot) (by exact live) (fun q h => saved q (List.mem_cons_of_mem _ h))
    intro i hi
    have sp : (restoreSlot s slot).regs.get .rsp = s.regs.get .rsp + 8#64 := by
      rw [restoreSlot, Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self), Regs.get_set_same]
    rw [sp, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact bytes _ (by simp; omega)

def seedCounter : List Instr := [⟨.mov .d (.reg .r12) (.imm 255#64),6⟩]

def activeStack (s : Cpu) : Val := s.regs.get .rsp-632#64
def capture : List Instr := callerEnter 584#64 7 ++ enterPointers
def entrySaved (s : Cpu) : Region := ⟨savedBase s,48⟩
def entryLink (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def restoreCaller : List Instr := [clearEax] ++ returnCode 584#64 7

structure Captured (s t : Cpu) : Prop where
  out : t.regs.get .rbx = s.regs.get .rdx
  point : t.regs.get .rbp = s.regs.get .rdi
  scalar : t.regs.get .r13 = s.regs.get .rsi
  stack : t.regs.get .rsp = activeStack s
  memory : t.mem = pushedMemory s 6
  pc : t.rip = s.rip+26#64
  live : t.ms = none

theorem capture_effect (s : Cpu) (live : s.ms = none) : Captured s (execute capture s) := by
  rw [capture,execute_append,caller_enter_execution _ _ _ live]
  obtain ⟨enteredLive,enteredPC,enteredRegs,enteredMem⟩ := entered_caller_state s 584#64 7
  obtain ⟨a,b,c,d,e,f,g⟩ := pointers_effect (enteredCaller s 584#64 7) (enteredLive.trans live)
  refine ⟨?_,?_,?_,?_,e.trans enteredMem,?_,g⟩
  · rw [a,enteredRegs,Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [b,enteredRegs,Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [c,enteredRegs,Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [d,enteredRegs,Regs.get_set_same,callerStack,activeStack]
    bv_omega
  · rw [f,enteredPC]; simp only [BitVec.add_assoc]; rfl

theorem capture_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (valid : (entrySaved s).Valid)
    (write : ∀ p, (entrySaved s).Contains p → canonical p = true ∧ a.writable p) :
    DataGrants a capture s := by
  rw [capture,data_grants_append,callerEnter,data_grants_append]
  refine ⟨⟨push_grants _ _ _ live ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩,
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩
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

structure ReturnReady (initial s : Cpu) : Prop where
  stack : s.regs.get .rsp = activeStack initial
  live : s.ms = none
  target : canonical (initial.mem.readSize .q (initial.regs.get .rsp)) = true
  link : s.mem.readSize .q (initial.regs.get .rsp) = initial.mem.readSize .q (initial.regs.get .rsp)
  area : (entrySaved initial).Valid
  saved : ∀ p, (entrySaved initial).Contains p → s.mem.read p = (pushedMemory initial 6).read p

structure Returned (initial s t : Cpu) : Prop where
  pc : t.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  stack : t.regs.get .rsp = initial.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = initial.regs.get (savedReg i)
  live : t.ms = none
  memory : t.mem = s.mem
  status : t.regs.get .rax = 0#64

theorem restore_data (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 56, canonical (s.regs.get .rsp+584#64+BitVec.ofNat 64 i) = true ∧
      a.readable (s.regs.get .rsp+584#64+BitVec.ofNat 64 i)) :
    DataGrants a restoreCaller s := by
  let c := X86.step clearEax s
  have effect := Crypto.BlsG1Double.Standard.X86_64.clear_effect s live
  have cLive : c.ms = none := by change (step Crypto.BlsG1Double.Standard.X86_64.clearStatus s).ms = none; rw [effect]; exact live
  have cSP : c.regs.get .rsp = s.regs.get .rsp := by
    change (step Crypto.BlsG1Double.Standard.X86_64.clearStatus s).regs.get .rsp = _
    simp (config := {decide := true}) [effect,Regs.get_set_ne]
  change DataGrants a (clearEax :: returnCode 584#64 7) s
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  change DataGrants a (returnCode 584#64 7) c
  unfold returnCode
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  rw [release_step _ _ _ cLive]
  apply pop_grants a _ returnSlots (by exact cLive) (by decide +kernel)
  intro i hi
  simpa only [releaseFrame,Regs.get_set_same,cSP] using read i hi

theorem restore_effect (initial s : Cpu) (ready : ReturnReady initial s) :
    Returned initial s (execute restoreCaller s) := by
  let c := X86.step Crypto.BlsG1Double.Standard.X86_64.clearStatus s
  have effect := Crypto.BlsG1Double.Standard.X86_64.clear_effect s ready.live
  have cLive : c.ms = none := by simp only [c,effect]; exact ready.live
  have cSP : c.regs.get .rsp = activeStack initial := by
    simpa (config := {decide := true}) [c,effect,Regs.get_set_ne] using ready.stack
  have cMem : c.mem = s.mem := by simp only [c,effect]
  have addr : c.regs.get .rsp+584#64+48#64 = initial.regs.get .rsp := by
    rw [cSP]; unfold activeStack; bv_omega
  have target : canonical (c.mem.readSize .q (c.regs.get .rsp+584#64+48#64)) = true := by
    rw [addr,cMem,ready.link]
    exact ready.target
  change Returned initial s (execute (returnCode 584#64 7) c)
  rw [caller_leave_execution _ _ _ cLive target]
  obtain ⟨sp,pc,memory⟩ := restored_stack_and_link c 584#64 7
  refine ⟨by rw [pc,addr,cMem,ready.link],?_,?_,(restored_live ..).trans cLive,memory.trans cMem,?_⟩
  · rw [sp,cSP]
    unfold activeStack
    bv_omega
  · intro i
    rw [restored_register,cMem]
    have atSaved : c.regs.get .rsp+584#64+BitVec.ofNat 64 (8 * (5 - i.val)) =
        (entrySaved initial).base+BitVec.ofNat 64 (savedOffset i) := by
      rw [cSP]
      unfold entrySaved savedBase savedOffset activeStack
      bv_omega
    rw [atSaved]
    have same : s.mem.readSize .q ((entrySaved initial).base+BitVec.ofNat 64 (savedOffset i)) =
        (pushedMemory initial 6).readSize .q ((entrySaved initial).base+BitVec.ofNat 64 (savedOffset i)) := by
      apply Crypto.BlsG1Double.Standard.X86_64.read64_agree
      intro j
      apply ready.saved
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ ready.area _ (by
        change savedOffset i+j.val < 48
        have := i.isLt
        have := j.isLt
        unfold savedOffset
        omega)
    rw [same,show (entrySaved initial).base = savedBase initial from rfl,← frame_saved_memory .entry]
    exact frame_saved_word .entry initial i
  · rw [restored_status]
    simp [c,effect,Regs.get_set_same]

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

private theorem pop_public (slots : List (GPR × Nat)) (s t : Cpu)
    (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (saved : ∀ slot ∈ slots, slot.1 ≠ .rsp) :
    parentTrace (slots.map popInstruction ++ [⟨.ret,1⟩]) s =
      parentTrace (slots.map popInstruction ++ [⟨.ret,1⟩]) t := by
  induction slots generalizing s t with
  | nil =>
    change [(s.rip,(⟨.ret,1⟩ : Instr),[(⟨false,s.regs.get .rsp,8⟩ : DataAccess)])] = [(t.rip,⟨.ret,1⟩,[⟨false,t.regs.get .rsp,8⟩])]
    rw [pc,sp]
  | cons slot rest ih =>
    have xp : (restoreSlot s slot).rip = (restoreSlot t slot).rip := by simp only [restoreSlot,pc]
    have xs : (restoreSlot s slot).regs.get .rsp = (restoreSlot t slot).regs.get .rsp := by
      simp only [restoreSlot,Regs.get_set_ne _ _ _ _ (saved slot List.mem_cons_self),Regs.get_set_same,sp]
    have obs (u : Cpu) : Crypto.P256.PointMul.X86_64.observes u (popInstruction slot) =
        some [⟨false,u.regs.get .rsp,8⟩] := by rw [observes_eq]; rfl
    simp only [List.map_cons,List.cons_append,parentTrace,obs,Option.getD_some,pop_step _ _ ls,
      pop_step _ _ lt,pc,sp,ih (restoreSlot s slot) (restoreSlot t slot) ls lt xp xs (fun i hi => saved i (List.mem_cons_of_mem _ hi))]

theorem restore_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace restoreCaller s = parentTrace restoreCaller t := by
  let x := step Crypto.BlsG1Double.Standard.X86_64.clearStatus s
  let y := step Crypto.BlsG1Double.Standard.X86_64.clearStatus t
  have hx := Crypto.BlsG1Double.Standard.X86_64.clear_effect s ls
  have hy := Crypto.BlsG1Double.Standard.X86_64.clear_effect t lt
  have cx : x.ms = none := by simp only [x,hx]; exact ls
  have cy : y.ms = none := by simp only [y,hy]; exact lt
  have xp : x.rip = y.rip := by simp only [x,y,hx,hy,pc]
  have xs : x.regs.get .rsp = y.regs.get .rsp := by
    simp (config := {decide := true}) [x,y,hx,hy,Regs.get_set_ne,sp]
  let m := releaseFrame x 584#64 7
  let n := releaseFrame y 584#64 7
  have mp : m.rip = n.rip := by simp only [m,n,releaseFrame,xp]
  have ms : m.regs.get .rsp = n.regs.get .rsp := by simp only [m,n,releaseFrame,Regs.get_set_same,xs]
  have tail := pop_public returnSlots m n cx cy mp ms (by decide +kernel)
  change (s.rip,clearEax,[]) :: (x.rip,_,[]) ::
      parentTrace (returnSlots.map popInstruction ++ [⟨.ret,1⟩])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 584#64),7⟩ x) =
    (t.rip,clearEax,[]) :: (y.rip,_,[]) ::
      parentTrace (returnSlots.map popInstruction ++ [⟨.ret,1⟩])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 584#64),7⟩ y)
  rw [release_step _ _ _ cx,release_step _ _ _ cy,pc,xp,tail]

theorem capture_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace capture s = parentTrace capture t := by
  have args (u : Cpu) (live : u.ms = none) :
      parentTrace enterPointers u =
        [(u.rip,enterPointers[0]!,[]),(u.rip+3#64,enterPointers[1]!,[]),
          (u.rip+6#64,enterPointers[2]!,[])] := by
    simp (config := {decide := true}) [enterPointers,parentTrace,Crypto.Poly1305.X86_64.step_mov,
      live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setReg,Cpu.getReg,
      Value.writeView,BitVec.add_assoc]
    repeat first | constructor | rfl
  rw [capture,parent_trace_append,parent_trace_append,
    caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
  obtain ⟨sl,scp,_,_⟩ := entered_caller_state s 584#64 7
  obtain ⟨tl,tcp,_,_⟩ := entered_caller_state t 584#64 7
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
  change [( (execute _ s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 584#64),7⟩ : Instr),([] : List DataAccess))] =
    [((execute _ t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 584#64),7⟩ : Instr),([] : List DataAccess))]
  rw [p s ls,p t lt,pc]

theorem seed_counter_state (s : Cpu) (live : s.ms = none) :
    execute seedCounter s = {s with regs := s.regs.set .r12 255#64, rip := s.rip+6#64} := by
  change step ⟨.mov .d (.reg .r12) (.imm 255#64),6⟩ s = _
  rw [step_mov_reg_imm _ _ _ live]
  have value (old : Val) : Value.writeView .d old (Value.trunc .d 255#64) = 255#64 := by rfl
  rw [value]


#print axioms capture_public
#print axioms seed_counter_state
#print axioms restore_public
#print axioms capture_effect
#print axioms capture_grants
#print axioms restore_data
#print axioms restore_effect
end Crypto.BlsG2Mul.Standard.X86_64
