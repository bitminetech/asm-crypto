import Proofs.BlsFastAggregateVerifyCached.X86Shift

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Shift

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


open Crypto.BlsXmd.X86_64 (wr)
open Crypto.X86_64 (Event byteView)

def copyStart := [leaWord .rsi .rsp 144 8,move .rdi .rsp,⟨.mov .d (.reg .rcx) (.imm 18#64),5⟩]

theorem start_checked (fast : Bool) : checkFragment fast 882 copyStart = true := by
  cases fast <;> decide +kernel

def moving (s : Cpu) := execute copyStart s

theorem set_count (s : Cpu) (ok : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 18#64),5⟩ s =
      {s with regs := s.regs.set .rcx 18#64, rip := s.rip + 5#64} := by
  rw [step_mov_reg_imm .d .rcx _ (show Live s from ok)]
  rfl

theorem vector_start (s : Cpu) (ok : s.ms = none) :
    let y := moving s
    y.regs.get .rsi = s.regs.get .rsp + 144#64 ∧ y.regs.get .rdi = s.regs.get .rsp ∧
    y.regs.get .rcx = 18#64 ∧ y.mem = s.mem ∧ y.rip = s.rip+16#64 ∧ y.ms = none ∧ y.flags.df = s.flags.df ∧
    y.regs.get .rsp = s.regs.get .rsp ∧ y.regs.get .rbx = s.regs.get .rbx ∧ y.regs.get .rbp = s.regs.get .rbp ∧
    y.regs.get .r12 = s.regs.get .r12 ∧ y.regs.get .r13 = s.regs.get .r13 := by
  simp (disch := exact ok) only [moving,copyStart,execute,List.foldl_cons,List.foldl_nil,lea_word_effect,move_effect]
  simp (disch := exact ok) only [set_count]
  simp (config := {decide := true}) [Regs.get_set_ne,BitVec.add_assoc,ok]

theorem start_path (s : Cpu) (ok : s.ms = none)
    (pc : s.rip = base+882#64) (image : loaded (bytes fast) base s)
    (code : CodeAuthority (bytes fast) base ra) :
    LinkedReplay (profileWrapperFamily fast base) ra s (record s.rip copyStart [[],[],[]]) (moving s) := by
  have obs : observations copyStart s = record s.rip copyStart [[],[],[]] := by
    simp (disch := exact ok) only [copyStart,observations,record,move_effect,lea_word_effect]
    rfl
  have grants : DataGrants ra copyStart s := by
    refine grants_from_events _ _ _ ?_ (checked_supported (start_checked fast))
    intro e member d hit
    rw [obs] at member
    have h := record_data (List.mem_flatMap.mpr ⟨e,member,hit⟩)
    simp at h
  obtain ⟨ev,p⟩ := wrapper_replay_image (start_checked fast) pc image code grants
    (vector_start s ok).2.2.2.2.2.1
  rw [← obs,← replay_observes p]
  exact profile_wrapper_linked p

def Rights (auth : Authority) (src dst : Val) : Prop :=
  ∀ i < 18, Granted auth (rd (src+BitVec.ofNat 64 (8 * i))) ∧ Granted auth (wr (dst+BitVec.ofNat 64 (8 * i)))

def moved (s : Cpu) := step repMove (copied s 18)

def moveTrace (s : Cpu) := transferTrace s 18 ++ [(s.rip,repMove,[])]

theorem transfer_path (s : Cpu) (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base ra)
    (pc : s.rip = base+898#64) (rights : Rights ra (s.regs.get .rsi) (s.regs.get .rdi))
    (proved : ∀ i ≤ 18, Copied s (copied s i) i) (n : Nat) (hn : n ≤ 18) :
    LinkedReplay (repFamily fast base) ra s (transferTrace s n) (copied s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have prev := ih (by omega)
    have h := proved n (by omega)
    have row : moveData (copied s n) =
        [rd (s.regs.get .rsi+BitVec.ofNat 64 (8*n)),wr (s.regs.get .rdi+BitVec.ofNat 64 (8*n))] := by
      rw [moveData,if_neg (h.more hn),h.source,h.target]
    have next := step_path _ (prev.keeps_code ⟨code.code,code.separate⟩ image) code
      (h.pc.trans pc) h.live (by
        rw [row]
        intro acc hit
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl|rfl
        · exact (rights n hn).1
        · exact (rights n hn).2)
    rw [row,h.pc] at next
    exact prev.append next

theorem move_path (s : Cpu) (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base ra)
    (pc : s.rip = base+898#64) (rights : Rights ra (s.regs.get .rsi) (s.regs.get .rdi))
    (proved : ∀ i ≤ 18, Copied s (copied s i) i) :
    LinkedReplay (repFamily fast base) ra s (moveTrace s) (moved s) := by
  have prev := transfer_path s image code pc rights proved 18 le_rfl
  have h := proved 18 le_rfl
  have zero : (copied s 18).regs.get .rcx = 0#64 := h.count
  have row : moveData (copied s 18) = [] := by rw [moveData,if_pos zero]
  have next := step_path _ (prev.keeps_code ⟨code.code,code.separate⟩ image) code
    (h.pc.trans pc) h.live (by simp [row])
  rw [row,h.pc] at next
  exact prev.append next

theorem trace_public (s t : Cpu) (pc : s.rip = t.rip) (src : s.regs.get .rsi = t.regs.get .rsi)
    (dst : s.regs.get .rdi = t.regs.get .rdi) (n : Nat) :
    transferTrace s n = transferTrace t n ∧ (transferTrace s n).length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    exact ⟨by rw [transferTrace,transferTrace,ih.1,pc,src,dst],
      by rw [transferTrace,List.length_append,ih.2];rfl⟩

#print axioms start_checked
#print axioms set_count
#print axioms vector_start
#print axioms start_path
#print axioms transfer_path
#print axioms move_path
#print axioms trace_public

end Crypto.BlsFastAggregateVerifyCached.X86_64.Shift
