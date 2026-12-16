import Proofs.KzgBatchInverse.X86EntryTrace
import Proofs.KzgFft.X86Reserve

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

variable {d : Context}
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state move loadWord)
open Crypto.HMACSHA256.X86_64 (saveRegister saveSlots)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)


open Crypto.Kzg.BatchInverse.X86_64 (trace_cat)
open Crypto.BlsG1Mul.Standard.X86_64 (parent_trace_length)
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


theorem enter_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace (callerEnter 88#64 4) s = parentTrace (callerEnter 88#64 4) t := by
  rw [callerEnter,trace_cat,trace_cat,push_public _ s t ls lt pc sp]
  have p (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = u.rip+10#64 := by
    change (X86.run (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  congr 1
  change [( (execute _ s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 88#64),4⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))] =
    [((execute _ t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 88#64),4⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))]
  rw [p s ls,p t lt,pc]


theorem args_public (adx : Bool) (s t : Cpu) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (size : s.regs.get .rsi = t.regs.get .rsi) (inv : s.regs.get .rcx = t.regs.get .rcx) :
    parentTrace (pointers adx) s = parentTrace (pointers adx) t := by
  simp (config := {decide := true}) (disch := first | exact ls | exact lt | rfl | decide)
    [pointers,setupOps,parentTrace,pc,Crypto.P256.PointMul.X86_64.observes,Crypto.P256.PointMul.X86_64.negate,
      step_mov_reg_reg,step_mov_reg_mem,size,inv,Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Cpu.setFlags,Cpu.setReg,Cpu.setRip,Regs.get_set_ne]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c = entryEvents d ∧ (entryEvents c).length ≤ 24 := by
  have pc : c.entry.rip = d.entry.rip := same.base
  have sp : c.entry.regs.get .rsp = d.entry.regs.get .rsp := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · rw [same.adx,capture_bytes,trace_cat,trace_cat,enter_public _ _ ls lt pc sp,
      caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
    obtain ⟨sl,scp,sr,_⟩ := entered_caller_state c.entry 88#64 4
    obtain ⟨tl,tcp,tr,_⟩ := entered_caller_state d.entry 88#64 4
    apply congrArg (parentTrace (callerEnter 88#64 4) d.entry ++ ·)
    apply args_public
    · rw [scp,tcp,pc]
    · exact sl.trans ls
    · exact tl.trans lt
    · rw [sr,tr];exact congrArg Request.count same.req
    · rw [sr,tr];exact congrArg Request.flag same.req
  · rw [parent_trace_length,setup_bytes];change 12 ≤ 24;decide

#print axioms entry_public
end Crypto.Kzg.Fft.X86_64
