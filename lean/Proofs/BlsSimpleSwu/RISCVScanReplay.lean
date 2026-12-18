import Proofs.BlsSimpleSwu.RISCVScan
import Proofs.BlsSimpleSwu.RISCVFrameReplay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3300000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (DataGrants observations public_fragment observations_length run_core)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG2Double.RISCV64 (aesOps loop testCycle scan_loop loopEvents test_grants)

def ScanReads (s : CPU) : Prop := ∀ n < 12, (Access.read
    (s.reg 2#5 + 288#64 + BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true

theorem ScanReads.data {s : CPU} (h : ScanReads s) (n : Nat) (bound : n < 12) :
    DataGrants (aesOps testCycle) (loop testCycle n (scanStart s)) := by
  have a := scan_init s
  have b := (scan_loop _ a.count n (by omega)).1
  apply test_grants
  rw [b.cursor, b.memory, a.cursor, a.memory]
  exact h n bound

theorem scan_position {base : Addr} {s : CPU}
    (pc : s.pc = base + 106#64) (n : Nat) (bound : n < 12) :
    (loop testCycle n (scanStart s)).pc = base + 114#64 := by
  have a := scan_init s
  rw [(scan_loop _ a.count n (by omega)).2, if_neg (by omega), a.pc, pc, BitVec.add_assoc]
  rfl

theorem cycle_checked : checkFragment 114 (aesOps testCycle) = true := by
  rw [← scan_cycle]
  exact scanBody_checked

def scanRegs : List Reg := [0, 29, 7]

theorem scan_loop_paired {base : Addr} (s t : CPU)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow scanRegs s t)
    (posS : ∀ n < 12, (loop testCycle n s).pc = base + 114#64)
    (posT : ∀ n < 12, (loop testCycle n t).pc = base + 114#64)
    (dataS : ∀ n < 12, DataGrants (aesOps testCycle) (loop testCycle n s))
    (dataT : ∀ n < 12, DataGrants (aesOps testCycle) (loop testCycle n t))
    (n : Nat) (fits : n ≤ 12) :
    Replay base s (loopEvents testCycle s n) (loop testCycle n s) ∧
      Replay base t (loopEvents testCycle s n) (loop testCycle n t) ∧
      PublicFlow scanRegs (loop testCycle n s) (loop testCycle n t) := by
  induction n with
  | zero => exact ⟨.nil _, .nil _, same⟩
  | succ n ih =>
    have before : n ≤ 12 := by omega
    have count : n < 12 := by omega
    obtain ⟨frontS, frontT, flow⟩ := ih before
    obtain ⟨is, es⟩ := frontS.keeps_code imageS entryS
    obtain ⟨it, et⟩ := frontT.keeps_code imageT entryT
    have stepS := fragment_replay cycle_checked (posS n count) is es (dataS n count)
    have stepT := fragment_replay cycle_checked (posT n count) it et (dataT n count)
    have visible := public_fragment (ops := (aesOps testCycle)) (selected := scanRegs)
      (by decide +kernel) flow
    rw [← visible.1] at stepT
    unfold aesOps at stepS stepT visible
    rw [run_core] at stepS stepT
    simp only [run_core] at visible
    exact ⟨frontS.append stepS, frontT.append stepT, visible.2⟩


theorem scan_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 106#64) (pcT : t.pc = base + 106#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (stack : s.reg 2#5 = t.reg 2#5) (dataS : ScanReads s) (dataT : ScanReads t) :
    ∃ events, events.length = 64 ∧ Replay base s events (execute scanTest (scanned s)) ∧
      Replay base t events (execute scanTest (scanned t)) := by
  have free (u : CPU) : DataGrants scanSetup u := DataGrants.no_memory _ _ (by decide +kernel)
  have firstS := fragment_replay scanSetup_checked pcS imageS entryS (free s)
  have firstT := fragment_replay scanSetup_checked pcT imageT entryT (free t)
  have same : PublicFlow [0#5, 2#5] s t := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rfl
    · exact stack
  have flow := public_fragment (ops := scanSetup) (selected := scanRegs) (by decide +kernel) same
  rw [← flow.1] at firstT
  obtain ⟨is, es⟩ := firstS.keeps_code imageS entryS
  obtain ⟨it, et⟩ := firstT.keeps_code imageT entryT
  obtain ⟨ls, lt, _⟩ := scan_loop_paired _ _ is it es et flow.2 (scan_position pcS) (scan_position pcT)
    dataS.data dataT.data 12 (by decide)
  obtain ⟨is', es'⟩ := ls.keeps_code is es
  obtain ⟨it', et'⟩ := lt.keeps_code it et
  have pos {u : CPU} (pc : u.pc = base + 106#64) : (scanned u).pc = base + 130#64 := by
    rw [(scan_effect _).pc, pc, BitVec.add_assoc]; rfl
  have last (u : CPU) : DataGrants scanTest u := DataGrants.no_memory _ _ (by decide +kernel)
  have endS := fragment_replay scanTest_checked (pos pcS) is' es' (last _)
  have endT := fragment_replay scanTest_checked (pos pcT) it' et' (last _)
  have visible : observations scanTest (scanned t) = observations scanTest (scanned s) := by
    have trace (u : CPU) : observations scanTest u = [[Access.fetch u.pc 4]] := by
      rw [scan_branch]; rfl
    rw [trace, trace, pos pcS, pos pcT]
  rw [visible] at endT
  refine ⟨_, ?_, (firstS.append ls).append endS, (firstT.append lt).append endT⟩
  have size (u : CPU) (n : Nat) : (loopEvents testCycle u n).length = 5 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [loopEvents, List.length_append, ih, observations_length, Nat.mul_succ]
      rfl
  rw [List.length_append, List.length_append, size, observations_length, observations_length]
  rfl

#print axioms ScanReads.data
#print axioms scan_position
#print axioms cycle_checked
#print axioms scan_loop_paired
#print axioms scan_paired

end Crypto.BlsSimpleSwu.RISCV64
