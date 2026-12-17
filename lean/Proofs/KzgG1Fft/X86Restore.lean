import Proofs.BlsG1Mul.X86BoundaryFrame
import Proofs.BlsG1Mul.X86StandardReplay
import Proofs.KzgG1Fft.X86Replay

namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq entrySaved)
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView savedReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append callerEnter enteredCaller
  caller_enter_execution entered_caller_state callerStack caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (saveRegister returnSlots returnCode popInstruction pop_step restoreSlot
  releaseFrame release_step saveSlots pushedMemory savedBase savedOffset frame_saved_word frame_saved_memory
  restored_stack_and_link restored_register restored_status restored_live)
def success := span false 64 1
def leaveFrame := span false 65 8

theorem restore_split : leave = success ++ leaveFrame := by decide +kernel

theorem restore_bytes : leaveFrame = returnCode 344#64 7 := by decide +kernel

set_option maxRecDepth 19000
set_option maxHeartbeats 2000000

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

def activeStack (s : Cpu) : Val := s.regs.get .rsp-392#64

structure ReturnReady (initial s : Cpu) : Prop where
  stack : s.regs.get .rsp = activeStack initial
  live : s.ms = none
  target : canonical (initial.mem.readSize .q (initial.regs.get .rsp)) = true
  link : s.mem.readSize .q (initial.regs.get .rsp) = initial.mem.readSize .q (initial.regs.get .rsp)
  area : (entrySaved initial).Valid
  saved : ∀ p, (entrySaved initial).Contains p → s.mem.read p = (pushedMemory initial 6).read p

structure RestoredFrame (initial s t : Cpu) : Prop where
  pc : t.rip = initial.mem.readSize .q (initial.regs.get .rsp)
  stack : t.regs.get .rsp = initial.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = initial.regs.get (savedReg i)
  live : t.ms = none
  memory : t.mem = s.mem
  status : t.regs.get .rax = s.regs.get .rax

theorem restore_data (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 56, canonical (s.regs.get .rsp+344#64+BitVec.ofNat 64 i) = true ∧
      a.readable (s.regs.get .rsp+344#64+BitVec.ofNat 64 i)) :
    DataGrants a leaveFrame s := by
  rw [restore_bytes]
  unfold returnCode
  refine ⟨⟨[],rfl,by simp⟩,?_⟩
  rw [release_step _ _ _ live]
  apply pop_grants a _ returnSlots (by exact live) (by decide +kernel)
  intro i hi
  simpa only [releaseFrame,Regs.get_set_same] using read i hi

theorem restore_effect (initial s : Cpu) (ready : ReturnReady initial s) :
    RestoredFrame initial s (execute leaveFrame s) := by
  rw [restore_bytes]
  have cSP := ready.stack
  have addr : s.regs.get .rsp+344#64+48#64 = initial.regs.get .rsp := by
    rw [cSP]; unfold activeStack; bv_omega
  have target : canonical (s.mem.readSize .q (s.regs.get .rsp+344#64+48#64)) = true := by
    rw [addr,ready.link]
    exact ready.target
  change RestoredFrame initial s (execute (returnCode 344#64 7) s)
  rw [caller_leave_execution _ _ _ ready.live target]
  obtain ⟨sp,pc,memory⟩ := restored_stack_and_link s 344#64 7
  refine ⟨by rw [pc,addr,ready.link],?_,?_,(restored_live ..).trans ready.live,memory,?_⟩
  · rw [sp,cSP]
    unfold activeStack
    bv_omega
  · intro i
    rw [restored_register]
    have atSaved : s.regs.get .rsp+344#64+BitVec.ofNat 64 (8 * (5 - i.val)) =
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
  · exact restored_status _ _ _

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
    parentTrace leaveFrame s = parentTrace leaveFrame t := by
  rw [restore_bytes]
  let m := releaseFrame s 344#64 7
  let n := releaseFrame t 344#64 7
  have mp : m.rip = n.rip := by simp only [m,n,releaseFrame,pc]
  have ms : m.regs.get .rsp = n.regs.get .rsp := by simp only [m,n,releaseFrame,Regs.get_set_same,sp]
  have tail := pop_public returnSlots m n ls lt mp ms (by decide +kernel)
  change (s.rip,_,[]) :: parentTrace (returnSlots.map popInstruction ++ [⟨.ret,1⟩])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 344#64),7⟩ s) =
    (t.rip,_,[]) :: parentTrace (returnSlots.map popInstruction ++ [⟨.ret,1⟩])
        (step ⟨.bin .add .q (.reg .rsp) (.imm 344#64),7⟩ t)
  rw [release_step _ _ _ ls,release_step _ _ _ lt,pc,tail]

end Crypto.Kzg.G1Fft.X86_64
