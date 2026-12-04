import Proofs.AES128GHASH.RISCV64.BlockReplay

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)

attribute [local irreducible] runDecoded runBlock runFullBlocks runFullCycle

theorem Replay.keeps_image {base : Addr} {s out : CPU} {ops : List GhashOp}
    {events : List (List Access)} (path : Replay base s ops events out)
    (code : loaded base s) (grants : CodeGrants imageBytes base s) :
    loaded base out ∧ CodeGrants imageBytes base out := by
  induction path with
  | nil => exact ⟨code, grants⟩
  | step _ allowed _ ih =>
    exact ih (code_loaded_after code grants allowed) (code_grants_after grants _)

theorem Replay.keeps_grant {base : Addr} {s out : CPU} {ops : List GhashOp}
    {events : List (List Access)} (path : Replay base s ops events out) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted out.mem = true := by
  induction path with
  | nil => exact allowed
  | step _ _ _ ih => exact ih (GhashOp.permitted_after _ _ a allowed)

theorem empty_gate_links :
    checkMemoryFragment 0x132 (emptyGate.map GhashOp.aes) = true := by decide +kernel

private theorem full_gate_links :
    checkMemoryFragment 0x136 (fullGate.map GhashOp.aes) = true := by decide +kernel

theorem replay_gates {base : Addr} {s : CPU} (pc : s.pc = base + 0x132#64)
    (code : loaded base s) (grants : CodeGrants imageBytes base s) (nonempty : count s ≠ 0#64) :
    ∃ events, Replay base s gatesCode events (guarded s) := by
  let middle := runDecoded emptyGate s
  have emptyFree : (emptyGate.map GhashOp.aes).all GhashOp.fetchOnly = true := by decide +kernel
  have first := replay_memory_fragment empty_gate_links pc code grants (register_grants emptyFree s)
  rw [map_run] at first
  have stepped : middle = {s with pc := s.pc + 4#64} := by
    change runDecoded emptyGate s = _
    rw [empty_gate_effect, if_neg nonempty]
  have nextPC : middle.pc = base + 0x136#64 := by
    rw [stepped, show ({s with pc := s.pc + 4#64} : CPU).pc = s.pc + 4#64 from rfl, pc, BitVec.add_assoc]
    rfl
  obtain ⟨keptCode, keptGrants⟩ := first.keeps_image code grants
  have fullFree : (fullGate.map GhashOp.aes).all GhashOp.fetchOnly = true := by decide +kernel
  have next := replay_memory_fragment full_gate_links nextPC keptCode keptGrants (register_grants fullFree middle)
  rw [map_run] at next
  exact ⟨_, first.append next⟩

theorem replay_full_cycle {base : Addr} {s : CPU} (pc : s.pc = base + 0x132#64)
    (code : loaded base s) (grants : CodeGrants imageBytes base s)
    (constant : hasReduction s) (full : 16 ≤ (count s).toNat)
    (readable : ∀ i < 16, (Access.read (s.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    ∃ events, Replay base s fullCycleCode events (runFullCycle s) := by
  have nonempty : count s ≠ 0#64 := by intro zero; rw [zero] at full; simp at full
  obtain ⟨guardEvents, gate⟩ := replay_gates pc code grants nonempty
  obtain ⟨guardPC, guardMem, guardRegs⟩ := full_guard_effect s full
  have stepped : (guarded s).pc = base + 0x15c#64 := by
    rw [guardPC, pc, BitVec.add_assoc]
    rfl
  have ready : hasReduction (guarded s) := (guardRegs 9#5 (by decide)).trans constant
  have data : ∀ i < 16, (Access.read ((guarded s).reg 12#5 + BitVec.ofNat 64 i) .byte).permitted
      (guarded s).mem = true := by
    intro i fit
    rw [guardRegs 12#5 (by decide), guardMem]
    exact readable i fit
  obtain ⟨kept, still⟩ := gate.keeps_image code grants
  obtain ⟨blockEvents, block⟩ := replay_block stepped kept still ready data
  unfold fullCycleCode runFullCycle
  exact ⟨guardEvents ++ blockEvents, gate.append block⟩

set_option maxRecDepth 8192 in
theorem replay_full_blocks {base : Addr} {s : CPU} (pc : s.pc = base + 0x132#64)
    (code : loaded base s) (grants : CodeGrants imageBytes base s)
    (constant : hasReduction s) (n : Nat)
    (enough : 16 * n ≤ (count s).toNat)
    (readable : ∀ i < 16 * n, (Access.read (s.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    ∃ events, Replay base s (fullProgram n) events (runFullBlocks s n) := by
  induction n with
  | zero =>
    unfold runFullBlocks fullProgram
    exact ⟨[], .nil _⟩
  | succ n ih =>
    let mid := runFullBlocks s n
    obtain ⟨pastEvents, past⟩ := ih (by omega) (fun i fit => readable i (by omega))
    have progress : FullProgress s mid n := full_blocks_progress s n (by omega) constant
    have remaining : 16 ≤ (count mid).toNat := by rw [progress.leftover]; omega
    have available : ∀ i < 16, (Access.read (mid.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted
        mid.mem = true := by
      intro i fit
      rw [progress.cursor, progress.memory, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact readable _ (by omega)
    obtain ⟨kept, still⟩ := past.keeps_image code grants
    obtain ⟨nextEvents, next⟩ := replay_full_cycle (progress.pc.trans pc) kept still
      progress.constant remaining available
    unfold runFullBlocks fullProgram
    exact ⟨pastEvents ++ nextEvents, past.append next⟩

#print axioms replay_full_blocks
end AES128GHASH.RV64
