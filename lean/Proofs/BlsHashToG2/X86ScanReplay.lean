import Proofs.BlsHashToG2.X86Branches

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.BlsG1Neg.X86_64 (observations_append)
open Crypto.BlsFp2Sgn0.X86_64 (foldWord)
open Crypto.BlsG1Double.X86_64 (fold_effect reduceOne)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

private theorem data_grants_append {r : Authority} {a b : List Instr} {s : Cpu} :
    DataGrants r (a ++ b) s ↔ DataGrants r a s ∧ DataGrants r b (execute a s) := by
  induction a generalizing s with
  | nil => simp [DataGrants,execute]
  | cons i a ih =>
    simp only [List.cons_append,DataGrants,ih,execute,List.foldl_cons,and_assoc]

def ScanRead (r : Authority) (z : Val) : Prop :=
  ∀ j < 96, canonical (z + BitVec.ofNat 64 j) = true ∧ r.readable (z + BitVec.ofNat 64 j)

private theorem fold_grants {r : Authority} {z : Val} (reads : ScanRead r z) (s : Cpu) (live : s.ms = none)
    (off n : Nat) (p : s.regs.get .rcx = z + BitVec.ofNat 64 off)
    (fit : off + 8 * n ≤ 96) : DataGrants r (List.replicate n foldWord).flatten s := by
  induction n generalizing s off with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, data_grants_append]
    have effect : execute foldWord s = {s with
        regs := (s.regs.set .rax (reduceOne s)).set .rcx (s.regs.get .rcx + 8#64)
        flags := Flags.logic .q (reduceOne s) (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor+1}
        rip := s.rip+7#64} := fold_effect s live
    constructor
    · refine ⟨⟨[⟨false, s.regs.get .rcx, 8⟩], ?_, ?_⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
      · simp [localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
      · rintro a seen pByte ⟨j, width, rfl⟩
        obtain rfl := List.mem_singleton.mp seen
        change j < 8 at width
        change canonical (s.regs.get .rcx + BitVec.ofNat 64 j) = true ∧ _
        rw [p, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact reads _ (by omega)
    · apply ih (execute foldWord s) (by rw [effect]; exact live) (off + 8) _ (by omega)
      rw [effect]
      simp [Regs.get_set_same, p, BitVec.ofNat_add, BitVec.add_assoc]

private theorem scan_grants {r : Authority} {z : Val} (reads : ScanRead r z) (s : Cpu) (live : s.ms = none)
    (pointer : s.regs.get .r14 + 1608#64 = z) : DataGrants r scan s := by
  rw [scan, data_grants_append]
  constructor
  · exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩
  · have shape := start_scan s live
    exact fold_grants reads _ (by rw [shape]; exact live) 0 12
      (by rw [shape]; simp [Regs.get_set_same, Regs.get_set_ne, pointer]) (by decide)

private theorem word_events (s : Cpu) (live : s.ms = none) : observations foldWord s =
    [(s.rip, foldWord[0]!, [⟨false, s.regs.get .rcx, 8⟩]), (s.rip+3#64, foldWord[1]!, [])] := by
  simp [observations, foldWord, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Size.bytes]
  change (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩ s).rip = s.rip+3#64
  rw [step_or_reg_op (s := s) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) (show Live s from live) rfl]

private theorem words_public (n : Nat) {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rcx = t.regs.get .rcx)
    (ls : s.ms = none) (lt : t.ms = none) :
    observations (List.replicate n foldWord).flatten s = observations (List.replicate n foldWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, observations_append, word_events _ ls, word_events _ lt, pc, address]
    have folded (s : Cpu) (live : s.ms = none) : execute foldWord s = {s with
        regs := (s.regs.set .rax (reduceOne s)).set .rcx (s.regs.get .rcx + 8#64)
        flags := Flags.logic .q (reduceOne s) (s.oracle.bits s.oracle.cursor) s.flags
        oracle := {s.oracle with cursor := s.oracle.cursor+1}
        rip := s.rip+7#64 } := fold_effect s live
    rw [ih (s := execute foldWord s) (t := execute foldWord t)
      (by rw [folded _ ls, folded _ lt, pc])
      (by rw [folded _ ls, folded _ lt, Regs.get_set_same, Regs.get_set_same, address])
      (by rw [folded _ ls]; exact ls) (by rw [folded _ lt]; exact lt)]

private theorem scan_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .r14 = t.regs.get .r14)
    (ls : s.ms = none) (lt : t.ms = none) : observations scan s = observations scan t := by
  have start (q : Cpu) (live : q.ms = none) : observations scanInit q =
      [(q.rip, scanInit[0]!, []), (q.rip+7#64, scanInit[1]!, [])] := by
    simp [observations, scanInit, localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip, fromReg]
  rw [scan, observations_append, observations_append, start _ ls, start _ lt, pc]
  rw [words_public 12 (s := execute scanInit s) (t := execute scanInit t)
    (by rw [start_scan _ ls, start_scan _ lt, pc])
    (by rw [start_scan _ ls, start_scan _ lt]; simp [Regs.get_set_ne, Regs.get_set_same, address])
    (by rw [start_scan _ ls]; exact ls) (by rw [start_scan _ lt]; exact lt)]


theorem scan_paired {fast : Bool} {base : Val} {s t : Cpu} {ra rb : Authority}
    (ps : s.rip = base+88#64) (pt : t.rip = base+88#64)
    (ls : s.ms = none) (lt : t.ms = none)
    (is : loaded (instructions fast) base s) (it : loaded (instructions fast) base t)
    (es : CodeAuthority (instructions fast) base ra) (et : CodeAuthority (instructions fast) base rb)
    (addr : s.regs.get .r14 = t.regs.get .r14)
    (rs : ScanRead ra (s.regs.get .r14 + 1608#64)) (rt : ScanRead rb (t.regs.get .r14 + 1608#64)) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) ra s events (scanned s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t events (scanned t) ∧ events.length = 26 := by
  obtain ⟨a,left⟩ := wrapper_replay_image (scan_shape fast) ps is es (scan_grants rs _ ls rfl) (scan_effect s ls).live
  obtain ⟨b,right⟩ := wrapper_replay_image (scan_shape fast) pt it et (scan_grants rt _ lt rfl) (scan_effect t lt).live
  have eq : a = b := by
    rw [replay_observes left,replay_observes right,scan_public (ps.trans pt.symm) addr ls lt]
  exact ⟨a,profile_wrapper_linked left,eq.symm ▸ profile_wrapper_linked right,
    by rw [replay_observes left,wrapper_observations_length]; rfl⟩

#print axioms scan_paired

end Crypto.BlsHashToG2.X86_64.Stages
