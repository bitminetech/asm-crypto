import Proofs.AES128GHASH.RISCV64.FullReplay
import Proofs.AES128GHASH.RISCV64.AccessGrants

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Poly1305.RISCV64 (CodeGrants)

private def scalarGhash (op : Crypto.RISCV64.Op) (width : Nat) : GhashOp :=
  .aes (.core (Crypto.Poly1305.RISCV64.scalar op width))

private theorem clear_ops :
    clearTail.map GhashOp.aes = [scalarGhash (.store .double 0 2 0) 2,
      scalarGhash (.store .double 0 2 8) 2, scalarGhash (.addi 5 0 0) 2] := rfl

private theorem clear_grants (s : CPU)
    (one : (Access.write (s.reg 2#5) .double).permitted s.mem = true)
    (two : (Access.write (s.reg 2#5 + 8#64) .double).permitted s.mem = true) :
    OperandGrants (clearTail.map GhashOp.aes) s := by
  let first := scalarGhash (.store .double 0 2 0) 2
  have same : (first.step s).reg 2#5 = s.reg 2#5 := rfl
  have second := first.permitted_after s _ two
  rw [clear_ops]
  refine ⟨?_, ?_, rfl, trivial⟩
  · change ((Access.write (s.reg 2#5 + 0#64) .double).permitted s.mem && true) = true
    rw [BitVec.add_zero]
    exact Bool.and_eq_true_iff.mpr ⟨one, rfl⟩
  · change ((Access.write ((first.step s).reg 2#5 + 8#64) .double).permitted (first.step s).mem && true) = true
    rw [same]
    exact Bool.and_eq_true_iff.mpr ⟨second, rfl⟩

private theorem copy_ops :
    copyTailByte.map GhashOp.aes = [scalarGhash (.add 6 12 5) 4, scalarGhash (.load .byte 7 6 0) 4,
      scalarGhash (.add 6 2 5) 4, scalarGhash (.store .byte 7 6 0) 4,
      scalarGhash (.addi 5 5 1) 2, scalarGhash (.branch .ltu 5 13 (-18#64)) 4] := rfl

private theorem copy_grants (s : CPU)
    (read : (Access.read (s.reg 12#5 + s.reg 5#5) .byte).permitted s.mem = true)
    (write : (Access.write (s.reg 2#5 + s.reg 5#5) .byte).permitted s.mem = true) :
    OperandGrants (copyTailByte.map GhashOp.aes) s := by
  let sourceStep := (scalarGhash (.add 6 12 5) 4).step s
  let byte := (scalarGhash (.load .byte 7 6 0) 4).step sourceStep
  let target := (scalarGhash (.add 6 2 5) 4).step byte
  have fromAddr : sourceStep.reg 6#5 = s.reg 12#5 + s.reg 5#5 := by
    change ((s.advance 4).put 6#5 (s.reg 12#5 + s.reg 5#5)).reg 6#5 = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false]
  have targetAddr : target.reg 6#5 = s.reg 2#5 + s.reg 5#5 := by
    change ((byte.advance 4).put 6#5 (byte.reg 2#5 + byte.reg 5#5)).reg 6#5 = _
    have sp : byte.reg 2#5 = s.reg 2#5 := by
      change (((sourceStep.advance 4).put 7#5 _)).reg 2#5 = _
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_true, if_false]
      change ((s.advance 4).put 6#5 _).reg 2#5 = _
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_true, if_false]
    have index : byte.reg 5#5 = s.reg 5#5 := by
      change (((sourceStep.advance 4).put 7#5 _)).reg 5#5 = _
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_true, if_false]
      change ((s.advance 4).put 6#5 _).reg 5#5 = _
      simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_true, if_false]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, if_true, if_false, sp, index]
  rw [copy_ops]
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, trivial⟩
  · change ((Access.read (sourceStep.reg 6#5 + 0#64) .byte).permitted sourceStep.mem && true) = true
    rw [BitVec.add_zero, fromAddr, show sourceStep.mem = s.mem from rfl]
    exact Bool.and_eq_true_iff.mpr ⟨read, rfl⟩
  · change ((Access.write (target.reg 6#5 + 0#64) .byte).permitted target.mem && true) = true
    rw [BitVec.add_zero, targetAddr, show target.mem = s.mem from rfl]
    exact Bool.and_eq_true_iff.mpr ⟨write, rfl⟩

private theorem copies_start :
    checkMemoryFragment 0x142 (copyTailByte.map GhashOp.aes) = true := by decide +kernel

attribute [local irreducible] runDecoded runBlock runCopies

set_option maxRecDepth 8192 in
theorem replay_copies {base : Addr} {s : CPU} (pc : s.pc = base + 0x142#64)
    (image : loaded base s) (grants : CodeGrants imageBytes base s)
    (length n : Nat) (len : count s = BitVec.ofNat 64 length)
    (zero : s.reg 5#5 = 0#64) (short : length < 16) (fit : n ≤ length)
    (apart : ∀ i < length, length ≤ (s.reg 12#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat)
    (readable : ∀ i < length,
      (Access.read (s.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (writable : ∀ i < length,
      (Access.write (s.reg 2#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    ∃ events, Replay base s (copyProgram n) events (runCopies s n) := by
  induction n with
  | zero => unfold copyProgram runCopies; exact ⟨[], .nil _⟩
  | succ n ih =>
    let mid := runCopies s n
    obtain ⟨priorEvents, prior⟩ := ih (by omega)
    have progress : CopyPrefix s mid length n := copied_prefix s length n len zero short (by omega) apart
    have cursor : mid.pc = base + 0x142#64 := by
      have relative := progress.pc
      rw [if_neg (by omega : ¬(0 < n ∧ n = length)), pc] at relative
      exact relative
    have read : (Access.read (mid.reg 12#5 + mid.reg 5#5) .byte).permitted mid.mem = true := by
      rw [progress.source, progress.index]
      exact prior.keeps_grant _ (readable n (by omega))
    have write : (Access.write (mid.reg 2#5 + mid.reg 5#5) .byte).permitted mid.mem = true := by
      rw [progress.stack, progress.index]
      exact prior.keeps_grant _ (writable n (by omega))
    obtain ⟨kept, still⟩ := prior.keeps_image image grants
    have next := replay_memory_fragment copies_start cursor kept still (copy_grants mid read write)
    rw [map_run] at next
    unfold copyProgram runCopies
    exact ⟨_, prior.append next⟩

private theorem clear_links :
    checkMemoryFragment 0x13c (clearTail.map GhashOp.aes) = true := by decide +kernel

private theorem select_links :
    checkMemoryFragment 0x158 (selectTail.map GhashOp.aes) = true := by decide +kernel

private theorem clear_keeps (s : CPU) (r : Reg)
    (safe : clearTail.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
    (runDecoded clearTail s).reg r = s.reg r := by
  have same : runDecoded clearTail s = Crypto.AES128CTR.RISCV64.runDecoded clearTail s := by
    simp only [runDecoded, Crypto.AES128CTR.RISCV64.runDecoded]
  rw [same]
  exact Crypto.AES128CTR.RISCV64.run_keeps_register clearTail s r
    (fun op seen => of_decide_eq_true (List.all_eq_true.mp safe op seen))

set_option maxRecDepth 8192 in
theorem replay_tail {base : Addr} {s : CPU} (pc : s.pc = base + 0x132#64)
    (image : loaded base s) (grants : CodeGrants imageBytes base s) (constant : hasReduction s)
    (length : Nat) (len : count s = BitVec.ofNat 64 length)
    (positive : 0 < length) (short : length < 16)
    (apart : ∀ i < length, 16 ≤ (s.reg 12#5 + BitVec.ofNat 64 i - s.reg 2#5).toNat)
    (readable : ∀ i < length, (Access.read (s.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (writable : ∀ i < length, (Access.write (s.reg 2#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (scratch : ∀ i < 16, (Access.read (s.reg 2#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (clearLow : (Access.write (s.reg 2#5) .double).permitted s.mem = true)
    (clearHigh : (Access.write (s.reg 2#5 + 8#64) .double).permitted s.mem = true) :
    ∃ events, Replay base s (tailCode length) events (runTailCycle s length) := by
  let checked := guarded s
  let cleared := runDecoded clearTail checked
  let copied := runCopies cleared length
  let prepared := runDecoded selectTail copied
  have countNat : (count s).toNat = length := by
    rw [len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have nonempty : count s ≠ 0#64 := by
    intro empty
    have value := congrArg BitVec.toNat empty
    change (count s).toNat = 0 at value
    omega
  obtain ⟨eGuard, gate⟩ := replay_gates pc image grants nonempty
  obtain ⟨guardPC, _, guardRegs⟩ := tail_guard_effect s (by rwa [countNat]) (by rwa [countNat])
  have guardSP : checked.reg 2#5 = s.reg 2#5 := guardRegs 2#5 (by decide)
  have guardAt : checked.pc = base + 0x13c#64 := by
    rw [show checked.pc = _ from guardPC, pc, BitVec.add_assoc]
    rfl
  have lowGrant : (Access.write (checked.reg 2#5) .double).permitted checked.mem = true := by
    rw [guardSP]
    exact gate.keeps_grant _ clearLow
  have highGrant : (Access.write (checked.reg 2#5 + 8#64) .double).permitted checked.mem = true := by
    rw [guardSP]
    exact gate.keeps_grant _ clearHigh
  obtain ⟨guardImage, guardGrant⟩ := gate.keeps_image image grants
  have clear := replay_memory_fragment clear_links guardAt guardImage guardGrant (clear_grants checked lowGrant highGrant)
  rw [map_run] at clear
  have preCopies := gate.append clear
  obtain ⟨clearedImage, clearedGrant⟩ := clear.keeps_image guardImage guardGrant
  have clearedAt : cleared.pc = base + 0x142#64 := by
    rw [show cleared.pc = _ from (clear_effect checked).2.2, guardAt, BitVec.add_assoc]
    rfl
  have clearedSP : cleared.reg 2#5 = s.reg 2#5 := (clear_keeps checked 2#5 (by decide)).trans guardSP
  have clearedSrc : cleared.reg 12#5 = s.reg 12#5 :=
    (clear_keeps checked 12#5 (by decide)).trans (guardRegs 12#5 (by decide))
  have clearedLen : count cleared = BitVec.ofNat 64 length :=
    (clear_keeps checked 13#5 (by decide)).trans ((guardRegs 13#5 (by decide)).trans len)
  have disjoint : ∀ i < length, length ≤ (cleared.reg 12#5 + BitVec.ofNat 64 i - cleared.reg 2#5).toNat := by
    intro i within
    rw [clearedSrc, clearedSP]
    exact Nat.le_trans (by omega) (apart i within)
  have clearedRead : ∀ i < length,
      (Access.read (cleared.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted cleared.mem = true := by
    intro i within
    rw [clearedSrc]
    exact preCopies.keeps_grant _ (readable i within)
  have clearedWrite : ∀ i < length,
      (Access.write (cleared.reg 2#5 + BitVec.ofNat 64 i) .byte).permitted cleared.mem = true := by
    intro i within
    rw [clearedSP]
    exact preCopies.keeps_grant _ (writable i within)
  have zero : cleared.reg 5#5 = 0#64 := (clear_effect checked).2.1
  obtain ⟨eCopies, copies⟩ := replay_copies clearedAt clearedImage clearedGrant length length clearedLen zero short
    (by omega) disjoint clearedRead clearedWrite
  have copyProgress : CopyPrefix cleared copied length length :=
    copied_prefix cleared length length clearedLen zero short (by omega) disjoint
  have copiedAt : copied.pc = base + 0x158#64 := by
    rw [copyProgress.pc, if_pos ⟨positive, rfl⟩, clearedAt, BitVec.add_assoc]
    rfl
  obtain ⟨copiedImage, copiedGrant⟩ := copies.keeps_image clearedImage clearedGrant
  have selectFree : (selectTail.map GhashOp.aes).all GhashOp.fetchOnly = true := by decide +kernel
  have select := replay_memory_fragment select_links copiedAt copiedImage copiedGrant (register_grants selectFree copied)
  rw [map_run] at select
  obtain ⟨readyImage, readyGrant⟩ := select.keeps_image copiedImage copiedGrant
  have readyAt : prepared.pc = base + 0x15c#64 := by
    rw [show prepared.pc = _ from (select_effect copied).2.2.2, copiedAt, BitVec.add_assoc]
    rfl
  have padded : Padded checked prepared length :=
    prepare_tail_effect checked length ((guardRegs 13#5 (by decide)).trans len) positive short
      (by intro i within; rw [guardRegs 12#5 (by decide), guardSP]; exact apart i within)
  have readyConstant : hasReduction prepared :=
    (padded.preserved 9#5 (by decide)).trans ((guardRegs 9#5 (by decide)).trans constant)
  have readyRead : ∀ i < 16, (Access.read (prepared.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted prepared.mem = true := by
    intro i within
    rw [padded.source, guardSP]
    exact (preCopies.append (copies.append select)).keeps_grant _ (scratch i within)
  obtain ⟨eBlock, block⟩ := replay_block readyAt readyImage readyGrant readyConstant readyRead
  unfold tailCode runTailCycle prepareTail
  simp only [List.append_assoc]
  exact ⟨_, gate.append (clear.append (copies.append (select.append block)))⟩

#print axioms replay_copies
#print axioms replay_tail
end AES128GHASH.RV64
