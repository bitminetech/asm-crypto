import Proofs.BlsFastAggregateVerifyCached.X86Test

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Scan

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)


open Crypto.BlsXmd.X86_64 (rd record record_data Granted)
open Crypto.BlsSign.X86_64.Wrapper (grants_from_events)
open Crypto.Poly1305.X86_64 (move loadWord move_effect load_word_effect lea_word_effect)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.ChaCha20.X86_64 (fromReg)

variable {fast : Bool} {base : Val} {ra rb : Authority} {s t : Cpu}


open Crypto.BlsG1Neg.X86_64 (observations_append)
open Crypto.BlsG1Double.X86_64 (testWord fold_effect)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (Event)

def rows (p : Val) := [[],[],[rd (p+96#64)],[],[rd (p+104#64)],[],
    [rd (p+112#64)],[],[rd (p+120#64)],[],[rd (p+128#64)],[],[rd (p+136#64)],[],[],[]]

def scanLog (s : Cpu) := record s.rip (zeroTest ++ [gate]) (rows (s.regs.get .rsp))

theorem first_log (s : Cpu) (live : s.ms = none) :
    observations scanInit s = record s.rip scanInit [[],[]] := by
  simp only [scanInit,observations,record,lea_word_effect s _ _ _ _ live]
  rfl

theorem word_log (s : Cpu) (live : s.ms = none) :
    observations testWord s = record s.rip testWord [[rd (s.regs.get .rcx)],[]] := by
  simp only [testWord,observations,record]
  rw [step_or_reg_op (s := s) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) (show Live s from live) rfl]
  simp (config := {decide := true}) [Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses,localAccesses,dataAccesses,operandAccess,rd,fromReg,
    Ea.addr,Ea.offset,Size.bytes]

theorem final_log (s : Cpu) (live : s.ms = none) :
    observations [compare,gate] s = record s.rip [compare,gate] [[],[]] := by
  simp only [compare,observations,record]
  rw [step_test_reg_reg (s := s) (len := 3) .q .rax .rax (show Live s from live)]
  rfl

theorem full_log (s : Cpu) (live : s.ms = none) :
    observations (zeroTest ++ [gate]) s = scanLog s := by
  have expanded : zeroTest ++ [gate] =
      scanInit ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++ (testWord ++
        (testWord ++ [compare,gate])))))) := rfl
  rw [expanded]
  simp (disch := exact live) only [observations_append,first_log,word_log,final_log,
    start_effect,fold_effect]
  simp (config := {decide := true}) [scanLog,expanded,scanInit,testWord,rows,record,
    Regs.get_set_ne,BitVec.add_assoc,leaWord]

def Reads (auth : Authority) (p : Val) := ∀ d ∈ (rows p).flatten, Granted auth d

theorem path (s : Cpu) (pc : s.rip = base+916#64)
    (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base ra)
    (live : s.ms = none) (reads : Reads ra (s.regs.get .rsp)) (can : canonical (s.rip+90#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) ra s (scanLog s) (tested s) := by
  have data : DataGrants ra (zeroTest ++ [gate]) s := by
    refine grants_from_events _ _ _ ?_ (checked_supported (checked fast))
    intro e member d hit
    rw [full_log s live,scanLog] at member
    exact reads d (record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩))
  obtain ⟨_,path⟩ := wrapper_replay_image (checked fast) pc image code data (result s live can).live
  rw [← full_log s live,← replay_observes path]
  exact profile_wrapper_linked path

#print axioms first_log
#print axioms word_log
#print axioms final_log
#print axioms full_log
#print axioms path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Scan
