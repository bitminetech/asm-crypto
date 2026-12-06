import Proofs.AES128GHASH.RISCV64.EntryReplay
import Proofs.AES128GHASH.RISCV64.TailReplay
import Proofs.AES128GHASH.RISCV64.FinishReplay
import Proofs.AES128GHASH.RISCV64.CallScope

namespace AES128GHASH.RV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (stackRegion_valid)

private theorem source_apart {base : Addr} (call : SerialInvocation base) (i : Nat) (fit : i < (count call.cpu).toNat) :
    32 ≤ (call.cpu.reg 12#5 + BitVec.ofNat 64 i - stackFloor call.cpu).toNat := by
  let p := call.cpu.reg 12#5 + BitVec.ofNat 64 i
  have readRegion : (sourceRegion call.cpu).Contains p :=
    caller_region_contains_offset _ call.sourceValid i fit
  have outside : ¬ (frameRegion call.cpu).Contains p :=
    fun overlap => call.ownership p (.inr overlap) (.inr (.inl readRegion))
  exact caller_outside_delta _ (stackRegion_valid _ _ call.stackAvailable) p outside

private theorem initial_source_read {base : Addr} (call : SerialInvocation base) (i : Nat) (fit : i < (count call.cpu).toNat) :
    (Access.read (call.cpu.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted call.cpu.mem = true :=
  read_byte_grant _ _ (call.sourceRead _ (caller_region_contains_offset _ call.sourceValid i fit))

private theorem initial_stack_read {base : Addr} (call : SerialInvocation base) (i : Nat) (fit : i < 32) :
    (Access.read (stackFloor call.cpu + BitVec.ofNat 64 i) .byte).permitted call.cpu.mem = true :=
  read_byte_grant _ _ (call.stackRead _ (caller_region_contains_offset _
    (stackRegion_valid _ _ call.stackAvailable) i fit))

private theorem initial_stack_write {base : Addr} (call : SerialInvocation base) (i : Nat) (fit : i < 32) :
    (Access.write (stackFloor call.cpu + BitVec.ofNat 64 i) .byte).permitted call.cpu.mem = true :=
  write_byte_grant _ _ (call.stackWrite _ (caller_region_contains_offset _
    (stackRegion_valid _ _ call.stackAvailable) i fit))

attribute [local irreducible] runDecoded runBody runFullBlocks runFullCycle runTailCycle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem entered_body_replay {base : Addr} (call : SerialInvocation base) :
    let opened := runDecoded enterCode call.cpu
    ∃ events, Replay base opened (bodyCode (count call.cpu).toNat) events (runBody opened) := by
  let initial := call.cpu
  let opened := runDecoded enterCode initial
  let n := (count initial).toNat / 16
  let rem := (count initial).toNat % 16
  let complete := runFullBlocks opened n
  have push := replay_serial_entry call
  have entry := enter_effect initial
  have cursor : opened.reg 12#5 = initial.reg 12#5 := entry_keeps initial 12#5 (by decide)
  have extent : count opened = count initial := entry_keeps initial 13#5 (by decide)
  have floor : opened.reg 2#5 = stackFloor initial := entry.stack
  have pc : opened.pc = base + 0x132#64 := by
    rw [show opened.pc = _ from entry.pc, show initial.pc = base from call.entry]
  obtain ⟨image, grants⟩ := push.keeps_image call.code call.executable
  have balance : 16 * n + rem = (count initial).toNat := by dsimp [n, rem]; omega
  have fits : 16 * n ≤ (count opened).toNat := by rw [extent]; omega
  have input : ∀ i < 16 * n,
      (Access.read (opened.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted opened.mem = true := by
    intro i within
    rw [cursor]
    exact push.keeps_grant _ (initial_source_read call i (by change i < (count initial).toNat; omega))
  obtain ⟨eFull, full⟩ := replay_full_blocks pc image grants entry.reduction n fits input
  obtain ⟨tailImage, tailGrants⟩ := full.keeps_image image grants
  have progress : FullProgress opened complete n := full_blocks_progress opened n fits entry.reduction
  have left : (count complete).toNat = rem := by
    rw [progress.leftover, extent]
    omega
  by_cases empty : rem = 0
  · refine ⟨eFull, ?_⟩
    unfold runBody bodyCode
    rw [extent]
    change Replay base opened (fullProgram n ++ (if rem = 0 then [] else _)) eFull
      (if rem = 0 then complete else _)
    rw [if_pos empty, if_pos empty, List.append_nil]
    exact full
  · have positive : 0 < rem := by omega
    have short : rem < 16 := Nat.mod_lt _ (by decide)
    have remReg : count complete = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq
      rw [left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have sp : complete.reg 2#5 = stackFloor initial := (progress.header 2#5 (by decide)).trans floor
    have address (i : Nat) : complete.reg 12#5 + BitVec.ofNat 64 i =
        initial.reg 12#5 + BitVec.ofNat 64 (16 * n + i) := by
      rw [progress.cursor, cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
    have disjoint : ∀ i < rem, 16 ≤ (complete.reg 12#5 + BitVec.ofNat 64 i - complete.reg 2#5).toNat := by
      intro i within
      rw [address, sp]
      exact Nat.le_trans (by decide) (source_apart call (16 * n + i) (by change 16 * n + i < (count initial).toNat; omega))
    have readable : ∀ i < rem,
        (Access.read (complete.reg 12#5 + BitVec.ofNat 64 i) .byte).permitted complete.mem = true := by
      intro i within
      rw [address]
      exact (push.append full).keeps_grant _ (initial_source_read call (16 * n + i) (by change 16 * n + i < (count initial).toNat; omega))
    have writable : ∀ i < rem,
        (Access.write (complete.reg 2#5 + BitVec.ofNat 64 i) .byte).permitted complete.mem = true := by
      intro i within
      rw [sp]
      exact (push.append full).keeps_grant _ (initial_stack_write call i (by omega))
    have scratch : ∀ i < 16,
        (Access.read (complete.reg 2#5 + BitVec.ofNat 64 i) .byte).permitted complete.mem = true := by
      intro i within
      rw [sp]
      exact (push.append full).keeps_grant _ (initial_stack_read call i (by omega))
    have clear1 : (Access.write (complete.reg 2#5) .double).permitted complete.mem = true := by
      rw [sp]
      have granted : (Access.write (stackFloor initial + 0#64) .double).permitted initial.mem = true :=
        call.stack_write_double 0 (by decide) (by decide)
      rw [BitVec.add_zero] at granted
      exact (push.append full).keeps_grant _ granted
    have clear2 : (Access.write (complete.reg 2#5 + 8#64) .double).permitted complete.mem = true := by
      rw [sp]
      exact (push.append full).keeps_grant _ (call.stack_write_double 8 (by decide) (by decide))
    obtain ⟨eTail, tail⟩ := replay_tail (progress.pc.trans pc) tailImage tailGrants progress.constant rem remReg
      positive short disjoint readable writable scratch clear1 clear2
    refine ⟨eFull ++ eTail, ?_⟩
    unfold runBody bodyCode
    rw [extent]
    change Replay base opened (fullProgram n ++ (if rem = 0 then [] else _)) _
      (if rem = 0 then complete else _)
    rw [if_neg empty, if_neg empty]
    exact full.append tail

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem replay_serial_call {base : Addr} (call : SerialInvocation base) :
    ∃ events, Replay base call.cpu (callCode (count call.cpu).toNat) events (runCall call.cpu) := by
  let initial := call.cpu
  let opened := runDecoded enterCode initial
  let processed := runBody opened
  have push := replay_serial_entry call
  obtain ⟨eBody, body⟩ := entered_body_replay call
  have entry := enter_effect initial
  have cursor : opened.reg 12#5 = initial.reg 12#5 := entry_keeps initial 12#5 (by decide)
  have extent : count opened = count initial := entry_keeps initial 13#5 (by decide)
  have floor : opened.reg 2#5 = stackFloor initial := entry.stack
  have apart : ∀ i < (count opened).toNat, 16 ≤ (opened.reg 12#5 + BitVec.ofNat 64 i - opened.reg 2#5).toNat := by
    intro i fit
    rw [cursor, floor]
    rw [extent] at fit
    exact Nat.le_trans (by decide) (source_apart call i fit)
  have onward : BodyResult opened processed := run_body_effect opened entry.reduction apart
  have returnAt : processed.pc = base + 0x132#64 :=
    onward.pc.trans (by rw [show opened.pc = _ from entry.pc, show initial.pc = base from call.entry])
  have pStack : processed.reg 2#5 = stackFloor initial := (onward.regs 2#5 (by decide)).trans floor
  have pY : processed.reg 10#5 = initial.reg 10#5 := (onward.regs 10#5 (by decide)).trans
    (entry_keeps initial 10#5 (by decide))
  have writes (i : Nat) (within : i < 16) :
      (Access.write (processed.reg 10#5 + BitVec.ofNat 64 i) .byte).permitted processed.mem = true := by
    rw [pY]
    have original : (Access.write (initial.reg 10#5 + BitVec.ofNat 64 i) .byte).permitted initial.mem = true :=
      write_byte_grant _ _ (call.stateWrite _ (caller_region_contains_offset _ call.stateValid i within))
    exact (push.append body).keeps_grant _ original
  have reads8 : (Access.read (processed.reg 2#5 + 16#64) .double).permitted processed.mem = true := by
    rw [pStack]
    exact (push.append body).keeps_grant _ (call.stack_read_double 16 (by decide) (by decide))
  have reads9 : (Access.read (processed.reg 2#5 + 24#64) .double).permitted processed.mem = true := by
    rw [pStack]
    exact (push.append body).keeps_grant _ (call.stack_read_double 24 (by decide) (by decide))
  obtain ⟨code, grants⟩ := (push.append body).keeps_image call.code call.executable
  obtain ⟨eFinish, finish⟩ := replay_finish returnAt code grants onward.count writes reads8 reads9
  unfold callCode runCall
  simp only [List.append_assoc]
  exact ⟨_, push.append (body.append finish)⟩

theorem replay_call {base : Addr} (call : Invocation base) :
    ∃ events, Replay base call.cpu (callCode (count call.cpu).toNat) events (runCall call.cpu) :=
  replay_serial_call call.serial

#print axioms replay_call
end AES128GHASH.RV64
