import Proofs.KzgBatchInverse.X86Start

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.Poly1305.X86_64 (callerEnter enteredCaller caller_enter_execution entered_caller_state move loadWord)
open Crypto.HMACSHA256.X86_64 (saveRegister saveSlots)
open Crypto.BlsG1Mul.Standard.X86_64 (observes_eq)

def enterPointers := [move .rbx .rdx,move .rbp .rdi,loadWord .r12 .rsi 0 3]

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
    (first : s.regs.get .rsi = t.regs.get .rsi) :
    parentTrace initial s = parentTrace initial t := by
  have args (u : Cpu) (live : u.ms = none) :
      parentTrace enterPointers u =
        [(u.rip,enterPointers[0]!,[]),(u.rip+3#64,enterPointers[1]!,[]),
          (u.rip+6#64,enterPointers[2]!,[⟨false,u.regs.get .rsi + 0,8⟩])] := by
    have rd (x : Cpu) (r q : GPR) (o : Val) (n : Nat) :
        Crypto.P256.PointMul.X86_64.observes x (loadWord r q o n) =
          some [⟨false,x.regs.get q + o,8⟩] := by
      rw [observes_eq]
      simp [Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,
        Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
    have mv (x : Cpu) (r q : GPR) : Crypto.P256.PointMul.X86_64.observes x (move r q) = some [] := rfl
    simp (config := {decide := true}) only [enterPointers,parentTrace,mv,rd,Option.getD_some,
      Crypto.Poly1305.X86_64.move_effect,Crypto.Poly1305.X86_64.load_word_effect,live,BitVec.add_zero,BitVec.add_assoc,Regs.get_set_ne,Regs.get_set_same]
    rfl
  have shape : initial = callerEnter 72#64 4 ++ enterPointers := rfl
  rw [shape,trace_cat,trace_cat,
    caller_enter_execution _ _ _ ls,caller_enter_execution _ _ _ lt]
  obtain ⟨sl,scp,sr,_⟩ := entered_caller_state s 72#64 4
  obtain ⟨tl,tcp,tr,_⟩ := entered_caller_state t 72#64 4
  rw [args _ (sl.trans ls),args _ (tl.trans lt),scp,tcp,pc]
  have k : (enteredCaller s 72#64 4).regs.get .rsi = (enteredCaller t 72#64 4).regs.get .rsi := by
    simp (config := {decide := true}) only [sr,tr,Regs.get_set_ne]
    exact first
  rw [k]
  apply congrArg (· ++ _)
  rw [callerEnter,trace_cat,trace_cat,push_public _ s t ls lt pc sp]
  have p (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = u.rip+10#64 := by
    change (X86.run (saveSlots.map (fun (r,n) => ⟨.push .q (.reg r),n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers _ _ live]
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  congr 1
  change [( (execute _ s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 72#64),4⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))] =
    [((execute _ t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 72#64),4⟩ : Instr),([] : List Crypto.ARM64.Imported.DataAccess))]
  rw [p s ls,p t lt,pc]

theorem capture_public {c d : Context} (same : Public c d)
    (h : Ready c c.entry) (g : Ready d d.entry) (ls : Live c.entry) (lt : Live d.entry) :
    parentTrace capture c.entry = parentTrace capture d.entry ∧ (parentTrace capture c.entry).length ≤ 20 := by
  have pc : c.entry.rip = d.entry.rip := same.base
  have sp : c.entry.regs.get .rsp = d.entry.regs.get .rsp := congrArg Stack.top same.stack
  have count : c.entry.regs.get .rsi = d.entry.regs.get .rsi := congrArg (fun r : Request => r.args.length) same.req
  exact ⟨initial_public _ _ ls lt pc sp count,by change 10 ≤ 20;decide⟩

end Crypto.Kzg.BatchInverse.X86_64
