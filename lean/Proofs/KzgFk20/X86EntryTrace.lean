import Proofs.BlsG1Mul.X86BoundaryReplay
import Proofs.KzgFk20.X86Reserve
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace parent_trace_length)
open Crypto.Poly1305.X86_64 (callerEnter entered_caller_state caller_enter_execution move move_effect leaWord lea_word_effect)

open Crypto.HMACSHA256.X86_64 (saveRegister saveSlots)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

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
  rw [callerEnter,parent_trace_append,parent_trace_append,push_public _ s t ls lt pc sp]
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
  have lea (u : Cpu) (q d : GPR) (i : Val) (n : Nat) : Crypto.P256.PointMul.X86_64.observes u (leaWord q d i n) = some [] := rfl
  simp only [pointers,parentTrace,mv,lea,Option.getD_some,move_effect,lea_word_effect,ls,lt,pc]


theorem entry_public (h : w.Initial b s) (g : w.Initial b' t) :
    entryEvents s = entryEvents t ∧ (entryEvents s).length ≤ 28 := by
  have pc := h.site.trans g.site.symm
  have sp : s.regs.get .rsp = t.regs.get .rsp := congrArg Stack.top (h.frame.symm.trans g.frame)
  have ls := h.live
  have lt := g.live
  unfold entryEvents
  constructor
  · have enter := enter_public s t ls lt pc sp
    rw [capture_bytes,parent_trace_append,parent_trace_append,enter,
      caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
    obtain ⟨sl,scp,_,_⟩ := entered_caller_state s 8#64 4
    obtain ⟨tl,tcp,_,_⟩ := entered_caller_state t 8#64 4
    exact congrArg (_ ++ ·) (args_public _ _ (by rw [scp,tcp,pc]) (sl.trans ls) (tl.trans lt))
  · rw [parent_trace_length];decide +kernel

#print axioms entry_public

end Session

end Crypto.Kzg.Fk20.X86_64
