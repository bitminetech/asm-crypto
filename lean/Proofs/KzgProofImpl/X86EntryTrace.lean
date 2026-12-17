import Proofs.KzgProofImpl.X86Reserve
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_length)
open Crypto.Poly1305.X86_64 (callerEnter entered_caller_state caller_enter_execution move move_effect leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (saveRegister saveSlots)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)
open Crypto.Kzg.BatchInverse.X86_64 (trace_cat)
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
    parentTrace (callerEnter 8#64 4) s = parentTrace (callerEnter 8#64 4) t := by
  rw [callerEnter,trace_cat,trace_cat,push_public _ s t ls lt pc sp]
  have p (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = u.rip+10#64 := by
    change (X86.run (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  congr 1
  change [( (execute _ s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 8#64),4⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))] =
    [((execute _ t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 8#64),4⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))]
  rw [p s ls,p t lt,pc]


open Crypto.Poly1305.X86_64 (step_add_operand)

theorem args_public (s t : Cpu) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace pointers s = parentTrace pointers t := by
  have mv (u : Cpu) (r q : GPR) : Crypto.P256.PointMul.X86_64.observes u (move r q) = some [] := rfl
  have lea (u : Cpu) (q : GPR) (i : Val) : Crypto.P256.PointMul.X86_64.observes u (leaWord q .r13 i 7) = some [] := rfl
  simp only [pointers,parentTrace,mv,lea,Option.getD_some,move_effect,lea_word_effect,ls,lt,pc]

theorem entry_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    entryEvents c.entry = entryEvents d.entry ∧ (entryEvents c.entry).length ≤ 28 := by
  have pc : c.entry.rip = d.entry.rip := same.base
  have sp : c.entry.regs.get .rsp = d.entry.regs.get .rsp := congrArg Stack.top same.stack
  unfold entryEvents
  constructor
  · have enter := enter_public c.entry d.entry ls lt pc sp
    rw [capture_bytes,trace_cat,trace_cat,enter,
      caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
    obtain ⟨sl,scp,_,_⟩ := entered_caller_state c.entry 8#64 4
    obtain ⟨tl,tcp,_,_⟩ := entered_caller_state d.entry 8#64 4
    exact congrArg (_ ++ ·) (args_public _ _ (by rw [scp,tcp,pc]) (sl.trans ls) (tl.trans lt))
  · rw [parent_trace_length];decide +kernel

end Crypto.Kzg.ProofImpl.X86_64
