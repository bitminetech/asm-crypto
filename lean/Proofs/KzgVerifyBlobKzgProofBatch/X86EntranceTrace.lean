import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceSave

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister saveEvents rangeEvents run_save_registers localAccesses)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state move_effect move loadWord)
open Crypto.BlsG1Neg.X86_64 (observations_append)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.BatchImages.X86_64 (captureArgs)

private theorem push_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    observations (slots.map pushInstruction) s = saveEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons pair remaining ih =>
    obtain ⟨r,n⟩ := pair
    simp only [List.map_cons, observations]
    rw [call_push_step _ _ live]
    have running : (saveRegister s (r,n)).ms = none := live
    have rest := ih _ running
    rw [rest]
    have sp : (saveRegister s (r,n)).regs.get .rsp = s.regs.get .rsp - 8#64 := Regs.get_set_same s.regs .rsp _
    rw [sp]
    rfl

private def adjust : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩

theorem startTrace (s : Cpu) (live : s.ms = none) :
    observations (callerEnter 104 4) s =
      saveEvents s.rip (s.regs.get .rsp) saveSlots ++ [(s.rip + 10#64,adjust,[])] := by
  have split : callerEnter 104 4 = saveSlots.map pushInstruction ++ [adjust] := rfl
  have pushed := run_save_registers saveSlots s live
  change execute (saveSlots.map pushInstruction) s = _ at pushed
  rw [split,observations_append,push_events _ _ live,pushed]
  have pos : (saveSlots.foldl saveRegister s).rip = s.rip + 10#64 := by
    simp only [saveSlots,List.foldl_cons,List.foldl_nil,saveRegister,BitVec.add_assoc]
    rfl
  change _ ++ [((saveSlots.foldl saveRegister s).rip,adjust,[])] = _
  rw [pos]

theorem loadTrace (s t : Cpu) (live : s.ms = none) (alive : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rsi = t.regs.get .rsi) :
    observations (captureArgs .blob) s = observations (captureArgs .blob) t := by
  have row (u : Cpu) (ok : u.ms = none) :
      observations (captureArgs .blob) u =
        [(u.rip,move .rbx .rdi,[]),(u.rip + 3#64,move .r14 .r8,[]),
         (u.rip + 3#64 + 3#64,move .r15 .r9,[]),
         (u.rip + 3#64 + 3#64 + 3#64,loadWord .r13 .rsi 16 4,[⟨false,u.regs.get .rsi + 16,8⟩])] := by
    simp only [captureArgs,observations]
    rw [move_effect _ .rbx _ ok,move_effect _ .r14 _ (by exact ok),move_effect _ .r15 _ (by exact ok)]
    simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,localAccesses,dataAccesses,operandAccess,move,loadWord,
      Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Size.bytes]
  rw [row s live,row t alive,pc,ptr]

variable {ctx : Context} {s t : Cpu}

theorem Save.trace (h : Save ctx s) (g : Save ctx t)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (blob : s.regs.get .rsi = t.regs.get .rsi) :
    log .save s = log .save t := by
  have pc := h.pc.trans g.pc.symm
  change observations (callerEnter 104 4 ++ captureArgs .blob) s =
    observations (callerEnter 104 4 ++ captureArgs .blob) t
  rw [observations_append,observations_append,startTrace s h.live,startTrace t g.live,
    caller_enter_execution _ _ _ h.live,caller_enter_execution _ _ _ g.live,pc,stack]
  obtain ⟨ls,ps,rs,_⟩ := entered_caller_state s 104 4
  obtain ⟨lt,pt,rt,_⟩ := entered_caller_state t 104 4
  exact congrArg (_ ++ ·) (loadTrace _ _ (ls.trans h.live) (lt.trans g.live)
    (by rw [ps,pt,pc]) (by rw [rs,rt];simp [blob]))

#print axioms Save.trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
