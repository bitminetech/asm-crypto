import Proofs.BlsFp6Neg.NestedMemory
import Proofs.BlsSimpleSwu.X86Scan
import Proofs.BlsSimpleSwu.X86ReturnReplay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView byteView_read64)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes observations_append)
open Crypto.BlsG2Double.X86_64 (testWord)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def wordEvents (pc ptr : Val) : Nat → List Event
  | 0 => []
  | n+1 => (pc, testWord[0]!, [⟨false, ptr, 8⟩]) :: (pc + 3#64, testWord[1]!, []) ::
      wordEvents (pc + 7#64) (ptr + 8#64) n

private theorem test_events (q : Cpu) (live : q.ms = none) :
      observations testWord q =
        [(q.rip, testWord[0]!, [⟨false, q.regs.get .rcx,8⟩]), (q.rip+3#64,testWord[1]!,[])] := by
    simp [observations,testWord,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset, Size.bytes]
    change (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)),3⟩ q).rip = q.rip+3#64
    rw [step_or_reg_op (s := q) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) (show Live q from live) rfl]

theorem word_events (n : Nat) (s : Cpu) (live : s.ms = none) :
    observations (List.replicate n testWord).flatten s =
      wordEvents s.rip (s.regs.get .rcx) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, observations_append, test_events s live,
      ih _ (by rw [fold_effect s live]; exact live), fold_effect s live, Regs.get_set_same]
    rfl

def scanEvents (pc sp : Val) :=
  [(pc, scanInit[0]!, []), (pc + 8#64, scanInit[1]!, [])] ++
    wordEvents (pc + 10#64) (sp + 288#64) 12 ++
    [(pc + 94#64, statusTest, []), (pc + 97#64, scanBranch, [])]

theorem scan_events (s : Cpu) (live : s.ms = none) :
    observations scan s = scanEvents s.rip (s.regs.get .rsp) := by
  have start : observations scanInit s =
      [(s.rip, scanInit[0]!, []), (s.rip + 8#64, scanInit[1]!, [])] := by
    simp [observations, scanInit, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
      Cpu.setReg, Cpu.setRip, fromReg]
  have last (u : Cpu) (alive : u.ms = none) :
      observations [statusTest, scanBranch] u =
        [(u.rip,statusTest,[]),(u.rip + 3#64,scanBranch,[])] := by
    simp [statusTest, scanBranch, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, alive,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]
  have a := scan_effect s live
  rw [scan_shape_exact, observations_append, ← show scanned s = execute scanCode s from rfl,
      last _ a.live, a.pc, scanCode, observations_append, start,
      word_events _ _ (by rw [start_effect _ live]; exact live), start_effect s live]
  simp (config := {decide := true}) [scanEvents, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

private theorem word_access (n : Nat) (pc ptr : Val) {e : Event} {a : DataAccess}
    (he : e ∈ wordEvents pc ptr n) (ha : a ∈ e.2.2) :
    ∃ i < n, a = ⟨false, ptr + BitVec.ofNat 64 (8*i), 8⟩ := by
  induction n generalizing pc ptr with
  | zero => cases he
  | succ n ih =>
    simp only [wordEvents, List.mem_cons] at he
    rcases he with rfl | rfl | later
    · exact ⟨0, by omega, by simpa using List.mem_singleton.mp ha⟩
    · cases ha
    · obtain ⟨i, fit, value⟩ := ih _ _ later
      refine ⟨i+1, by omega, ?_⟩
      rw [value,BitVec.add_assoc,← BitVec.ofNat_add,show 8 + 8*i = 8*(i+1) by omega]

def ScanReads (rights : Authority) (s : Cpu) : Prop :=
  ∀ i < 12, ∀ p, DataByte ⟨false, s.regs.get .rsp + 288#64 + BitVec.ofNat 64 (8*i), 8⟩ p →
    canonical p = true ∧ rights.readable p

theorem scan_grants {rights : Authority} (s : Cpu) (live : s.ms = none) (read : ScanReads rights s) :
    DataGrants rights scan s := by
  apply grants_from_events
  · intro e he a ha p hit
    rw [scan_events s live, scanEvents, List.mem_append, List.mem_append] at he
    rcases he with (front | words) | back
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at front
      rcases front with rfl | rfl <;> cases ha
    · obtain ⟨i,fit,rfl⟩ := word_access _ _ _ words ha
      exact read i fit p hit
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at back
      rcases back with rfl | rfl <;> cases ha
  · exact checked_supported (scan_checked false)

def zeroOr (s : Cpu) : Val :=
  let d := readFp2 (byteView s.mem) (s.regs.get .rsp + 288#64)
  d.c0.orReduce ||| d.c1.orReduce

structure Tested (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if zeroOr s = 0 then 99#64 else 176#64)
  kept : ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  live : t.ms = none

theorem test_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 176#64) = true) :
    Tested s (execute scan s) := by
  have a := scan_effect s live
  have b := route_zero (scanned s) a.live (by rw [a.pc, BitVec.add_assoc]; exact target)
  have view (p : Val) : readLimbs s.mem p = readWords (byteView s.mem) p := by
    simp only [readLimbs, readWords, byteView_read64]
    rfl
  have z : (scanned s).regs.get .rax = zeroOr s := by
    rw [a.reduced, view, view, show (336#64 : Val) = 288#64 + 48#64 from rfl, ← BitVec.add_assoc]
    rfl
  rw [scan_shape_exact, execute_append]
  change Tested s (execute [statusTest,scanBranch] (scanned s))
  refine ⟨?_, ?_, b.memory.trans a.memory, b.live⟩
  · rw [b.pc, a.pc, z, BitVec.add_assoc]
    split <;> rfl
  · rw [b.registers]; exact a.kept

theorem scan_replay (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 109#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base rights)
    (read : ScanReads rights s) (target : canonical (base + 285#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      (scanEvents (base + 109#64) (s.regs.get .rsp)) (execute scan s) ∧
      Tested s (execute scan s) := by
  have done := test_effect s live (by rw [pc, BitVec.add_assoc]; exact target)
  obtain ⟨ev,path⟩ := wrapper_replay_image (scan_checked fast) pc image code (scan_grants s live read) done.live
  have trace := replay_observes path
  rw [scan_events _ live, pc] at trace
  rw [trace] at path
  exact ⟨profile_wrapper_linked path, done⟩

#print axioms word_events
#print axioms scan_events
#print axioms scan_grants
#print axioms test_effect
#print axioms scan_replay

end Crypto.BlsSimpleSwu.X86_64
