import Proofs.KzgBitReversal.X86ScanReplay

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (enteredFrame entered_frame_stack entered_frame_register entered_frame_live
  entered_frame_pc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem invocation_replay {base : Val} {rights : Authority} (bits stride : Nat) (s : Cpu) (site : s.rip = base + 6#64) (live : s.ms = none)
    (legal : CodeCanonical base) (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (length : s.regs.get .rsi = BitVec.ofNat 64 (2 ^ bits)) (size : s.regs.get .rdx = BitVec.ofNat 64 stride)
    (valid : (arena (s.regs.get .rdi) bits stride).Valid) (stackValid : (stackRegion s).Valid)
    (separate : (arena (s.regs.get .rdi) bits stride).Disjoint (stackRegion s))
    (image : loaded x86Instructions base s) (grants : CodeGrants base rights)
    (scratch : ∀ j < 56, let p := (stackRegion s).base + BitVec.ofNat 64 j
      canonical p = true ∧ rights.writable p)
    (stackRead : ∀ p, (stackRegion s).Contains p → canonical p = true ∧ rights.readable p)
    (allowed : ArenaGrants rights (s.regs.get .rdi) bits stride) :
    ∃ events, Replay x86Instructions base rights s (invocationCode bits stride) events
      (execute (invocationCode bits stride) s) := by
  have result := serial_call bits stride s site live legal target bitsFit strideFit multiple length size valid stackValid separate
  have extent : 2 ^ bits * stride ≤ 2 ^ 64 := by
    change (s.regs.get .rdi).toNat + 2 ^ bits * stride ≤ 2 ^ 64 at valid
    omega
  let entered := execute entry s
  let frame := execute saveAndAllocate s
  have init := entry_effect s site live legal
  have atSave : s.rip = base + BitVec.ofNat 64 6 := site
  have frameLive : frame.ms = none := by
    rw [show frame = execute saveAndAllocate s from rfl, save_outcome s live]
    exact (entered_frame_live .key s).trans live
  have atGuard : frame.rip = base + 20#64 := by
    rw [show frame = execute saveAndAllocate s from rfl, save_outcome s live, entered_frame_pc, site, BitVec.add_assoc]
    rfl
  obtain ⟨prologueEvents, prologue⟩ := fragment_replay save_checked atSave image grants (save_data rights s live scratch) frameLive
  have frameImage := keeps_code prologue image grants
  have guardLive : (execute entryGuard frame).ms = none := by
    have active := init.live
    rw [entry_partition, execute_append] at active
    exact active
  obtain ⟨guardEvents, guard⟩ := fragment_replay entry_guard_checked atGuard frameImage grants
    (entry_guard_without_data rights frame) guardLive
  have entryReplay : Replay x86Instructions base rights s entry (prologueEvents ++ guardEvents) entered := by
    rw [show entered = execute entry s from rfl, entry_partition, execute_append]
    exact prologue.append guard
  have entryImage := keeps_code entryReplay image grants
  by_cases empty : stride = 0
  · subst stride
    have atExit : entered.rip = base + 135#64 := by rw [init.pc, site, size, BitVec.add_assoc]; rfl
    have finalLive := result.abi.live
    rw [invocationCode, if_pos rfl, List.append_nil, execute_append] at finalLive
    obtain ⟨_, epilogue⟩ := fragment_replay exit_checked atExit entryImage grants
      (exit_data rights s entered init.live init.stack stackValid stackRead) finalLive
    rw [invocationCode, if_pos rfl, List.append_nil, execute_append]
    exact ⟨_, entryReplay.append epilogue⟩
  · let ready := execute setup entered
    let body := execute (scanCode bits stride (2 ^ bits) 0) ready
    have nonzero : s.regs.get .rdx ≠ 0#64 := by
      rw [size]
      intro h
      have zero := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt strideFit, BitVec.toNat_zero] at zero
      exact empty zero
    have setupPC : entered.rip = base + 25#64 := by rw [init.pc, if_neg nonzero, site, BitVec.add_assoc]; rfl
    obtain ⟨regs, pc, memory, active⟩ := setup_effect entered bits bitsFit init.live
      ((init.regs .rsi (by decide)).trans length)
    have start : ready.rip = base + 41#64 := by rw [pc, setupPC, BitVec.add_assoc]; rfl
    have pointer : ready.regs.get .rbx = s.regs.get .rdi := by
      rw [regs]
      simpa (config := {decide := true}) [Regs.get_set_ne] using init.regs .rdi (by decide)
    have stack : ready.regs.get .rsp = (stackRegion s).base := by
      rw [regs]
      simpa (config := {decide := true}) [Regs.get_set_ne] using init.stack
    have boot : ScanReady bits stride 0 ready := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [regs] <;> simp (config := {decide := true}) [Regs.get_set_ne]
      · exact (init.regs .rdx (by decide)).trans size
      · exact (init.regs .rsi (by decide)).trans length
    let source := entries (bits := bits) (stride := stride) (s.regs.get .rdi) s.mem.read
    have initial : entries (bits := bits) (stride := stride) (ready.regs.get .rbx) ready.mem.read = source := by
      rw [pointer, memory, init.memory]
      funext i j
      let p := address (s.regs.get .rdi) i j
      exact prologue_outside s stackValid p (fun inside => separate p ⟨address_in_arena valid i j, inside⟩)
    have correct : PrefixCorrect source (entries (ready.regs.get .rbx) ready.mem.read) 0 := by
      rw [initial]
      exact prefix_empty source
    have bodyReady : (arena (ready.regs.get .rbx) bits stride).Valid := by rwa [pointer]
    have scan := scan_effect (2 ^ bits) 0 ready start legal active bitsFit strideFit (Nat.pos_of_ne_zero empty)
      multiple extent bodyReady (Nat.zero_add _) boot source correct
    obtain ⟨_, startReplay⟩ := fragment_replay setup_checked setupPC entryImage grants
      (setup_without_data rights entered) active
    have readyImage := keeps_code startReplay entryImage grants
    have firstPC : ready.rip = base + (if 2 ^ bits = 0 then 135#64 else 41#64) := by
      rw [if_neg (Nat.ne_of_gt (Nat.two_pow_pos bits))]
      exact start
    have bodyGrant : ArenaGrants rights (ready.regs.get .rbx) bits stride := by rwa [pointer]
    obtain ⟨_, loopReplay⟩ := scan_replay (2 ^ bits) 0 ready firstPC readyImage grants legal active bitsFit strideFit
      (Nat.pos_of_ne_zero empty) multiple extent bodyReady (Nat.zero_add _) boot bodyGrant
    have bodyImage := keeps_code loopReplay readyImage grants
    have atExit : body.rip = base + 135#64 := by
      rw [scan.pc, if_neg (Nat.ne_of_gt (Nat.two_pow_pos bits)), start, BitVec.add_assoc]
      rfl
    have finalLive := result.abi.live
    rw [invocationCode, if_neg empty, execute_append, execute_append, execute_append] at finalLive
    obtain ⟨_, epilogue⟩ := fragment_replay exit_checked atExit bodyImage grants
      (exit_data rights s body scan.live (scan.stack.trans stack) stackValid stackRead) finalLive
    rw [invocationCode, if_neg empty, execute_append, execute_append, execute_append]
    exact ⟨_, (entryReplay.append (startReplay.append loopReplay)).append epilogue⟩

end Crypto.KzgBitReversal.X86_64
