import Proofs.KzgVerifyBlobKzgProofBatch.X86Reject
import Proofs.HMACSHA256.X86FrameTrace

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject

open X86
open Crypto.Kzg.BatchImages.X86_64 (leave record)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (observations observations_append)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

private theorem plain_trace (code : List Instr) (s : Cpu)
    (approved : ∀ i ∈ code, ∀ t, Crypto.BlsFpNeg.X86_64.localAccesses t i =
      Crypto.HMACSHA256.X86_64.localAccesses t i) : observations code s = rangeEvents code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [observations, rangeEvents, approved i List.mem_cons_self,
      ih (step i s) (fun j h => approved j (List.mem_cons_of_mem _ h))]

private theorem restore_sp (s : Cpu) (item : GPR × Nat) (fixed : item.1 ≠ .rsp) :
    (restoreSlot s item).regs.get .rsp = s.regs.get .rsp + 8#64 := by
  simp only [restoreSlot, Regs.get_set_ne _ _ _ _ fixed, Regs.get_set_same]

private theorem pop_events (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none)
    (fixed : ∀ item ∈ slots, item.1 ≠ .rsp) :
    rangeEvents (slots.map popInstruction ++ [⟨.ret, 1⟩]) s = restoreEvents s.rip (s.regs.get .rsp) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have kept := fixed item List.mem_cons_self
    have following := ih (restoreSlot s item) live (fun p h => fixed p (List.mem_cons_of_mem _ h))
    change (_, _, _) :: rangeEvents (rest.map popInstruction ++ [⟨.ret, 1⟩])
      (step (popInstruction item) s) = _
    rw [pop_step _ _ live, following, restore_sp _ _ kept]
    rfl

theorem return_events (s : Cpu) (live : s.ms = none) :
    observations (leave .blob) s =
      (s.rip, ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩, []) ::
        restoreEvents (s.rip + 4#64) (s.regs.get .rsp + 104#64) returnSlots := by
  change observations (returnCode 104#64 4) s = _
  have agrees : ∀ i ∈ returnCode 104#64 4, ∀ t,
      Crypto.BlsFpNeg.X86_64.localAccesses t i = Crypto.HMACSHA256.X86_64.localAccesses t i := by
    intro i found t
    simp only [returnCode, returnSlots, List.map, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [plain_trace _ _ agrees]
  have fixed : ∀ item ∈ returnSlots, item.1 ≠ .rsp := by
    intro item member
    simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h <;> subst item <;> decide
  let mid := s
  let next := releaseFrame mid 104#64 4
  have later := pop_events returnSlots next live fixed
  have released : step ⟨.bin .add .q (.reg .rsp) (.imm 104#64), 4⟩ mid = next :=
    release_step mid 104#64 4 live
  change (_, _, _) :: rangeEvents _ (step ⟨.bin .add .q (.reg .rsp) (.imm 104#64), 4⟩ mid) = _
  rw [released]
  change _ :: rangeEvents (returnSlots.map popInstruction ++ [⟨.ret, 1⟩]) next = _
  rw [later]
  simp (config := {decide := true}) [next, releaseFrame, mid,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]


def log (k : Check) (s : Cpu) := observations (test k) s ++ observations (exitOps k) (tested k s)

theorem same_trace (k : Check) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (rs : s.regs.get .rax = k.raw) (rt : t.regs.get .rax = k.raw) :
    log k s = log k t := by
  let a := tested k s
  let b := tested k t
  have la : a.ms = none := by cases k <;> exact ls
  have lb : b.ms = none := by cases k <;> exact lt
  have here : a.rip = b.rip := by simp only [a,b,tested,pc,rs,rt]
  have stack : a.regs.get .rsp = b.regs.get .rsp := by cases k <;> exact sp
  have stepPC (k : Check) (s : Cpu) (live : s.ms = none) :
      (execute (report k) s).rip = s.rip + (if k = Check.parse then 0#64 else 5#64) := by
    cases k
    case parse => simp [execute,report]
    all_goals simp only [report,execute,List.foldl_cons,List.foldl_nil,
      step_mov_reg_imm _ _ _ (show Live s from live)]
    all_goals rfl
  have rep : observations (report k) a = observations (report k) b := by
    cases k <;> simp only [report,observations,here] <;> rfl
  have sa := reported k a (by cases k <;> exact rs) la
  have sb := reported k b (by cases k <;> exact rt) lb
  unfold log exitOps
  rw [gate_log k s ls,gate_log k t lt,pc,observations_append,observations_append]
  rw [rep,return_events _ sa.2.1,return_events _ sb.2.1,stepPC k a la,stepPC k b lb,
    sa.2.2.2.1,sb.2.2.2.1,here,stack]

#print axioms return_events
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
