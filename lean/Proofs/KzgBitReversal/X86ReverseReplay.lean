import Proofs.KzgBitReversal.X86Sites

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem reverse_replay {base : Val} {authority : Authority} (n : Nat) (s : Cpu)
    (location : s.rip = base + 44#64) (image : loaded x86Instructions base s)
    (entry : CodeGrants base authority) (legal : CodeCanonical base)
    (live : s.ms = none) (fits : n < 2 ^ 64) (count : s.regs.get .rcx = BitVec.ofNat 64 n) :
    ∃ events, Replay x86Instructions base authority s (reverseCode n) events (execute (reverseCode n) s) := by
  induction n generalizing s with
  | zero =>
    have doesReturn : canonical (s.rip + 23#64) = true := by
      rw [location, BitVec.add_assoc]
      exact legal 67 (by decide)
    have guardLive := (reverse_guard_effect s live doesReturn).2.2.1
    exact fragment_replay reverse_guard_checked location image entry (reverse_guard_without_data authority s) guardLive
  | succ n ih =>
    have doesReturn : canonical (s.rip + 23#64) = true := by
      rw [location, BitVec.add_assoc]
      exact legal 67 (by decide)
    let tested := execute reverseGuard s
    let prepared := execute reverseData tested
    let next := step reverseBack prepared
    obtain ⟨subtract, positive, _⟩ := Crypto.KzgCellIndices.count_successor n fits
    have notEmpty : s.regs.get .rcx ≠ 0#64 := fun zero => positive (count.symm.trans zero)
    obtain ⟨guardRegs, _, active, guardPC⟩ := reverse_guard_effect s live doesReturn
    have atData : tested.rip = base + 49#64 := by
      rw [guardPC, if_neg notEmpty, location, BitVec.add_assoc]
      rfl
    obtain ⟨guardEvents, guard⟩ := fragment_replay reverse_guard_checked location image entry
      (reverse_guard_without_data authority s) active
    have imageAtData := keeps_code guard image entry
    obtain ⟨_, _, nextCount, preparedPC, _, preparedLive, _⟩ := reverse_data tested active
    have jump : prepared.rip + 2#64 + (-23#64) = s.rip := by
      rw [preparedPC, guardPC, if_neg notEmpty]
      simp only [BitVec.add_assoc]
      change s.rip + (5#64 + (16#64 + (2#64 + (-23#64)))) = s.rip
      rw [show (5#64 + (16#64 + (2#64 + (-23#64)))) = 0#64 by decide +kernel, BitVec.add_zero]
    have resume : canonical s.rip = true := by rw [location]; exact legal 44 (by decide)
    have stepped : next = prepared.setRip s.rip := reverse_back prepared s.rip preparedLive jump resume
    have nextLive : next.ms = none := by rw [stepped]; exact preparedLive
    have atTop : next.rip = base + 44#64 := by rw [stepped]; exact location
    have counted : next.regs.get .rcx = BitVec.ofNat 64 n := by
      rw [stepped]
      change prepared.regs.get .rcx = _
      rw [nextCount, guardRegs, count, subtract]
    have after : (execute (reverseData ++ [reverseBack]) tested).ms = none := by
      rw [execute_append]
      exact nextLive
    obtain ⟨bodyEvents, body⟩ := fragment_replay reverse_data_checked atData imageAtData entry
      (reverse_data_without_data authority tested) after
    have step := guard.append body
    have complete : Replay x86Instructions base authority s reverseStep (guardEvents ++ bodyEvents) next := by
      simpa only [data_partition, List.append_assoc, execute_append, execute, List.foldl_cons, List.foldl_nil] using step
    have nextImage := keeps_code complete image entry
    obtain ⟨_, tail⟩ := ih next atTop nextImage nextLive (by omega) counted
    rw [reverseCode, execute_append]
    exact ⟨_, complete.append tail⟩

end Crypto.KzgBitReversal.X86_64
