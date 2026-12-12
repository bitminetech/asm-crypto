import Proofs.KzgBitReversal.X86ScanTrace
import Proofs.KzgBitReversal.X86Serial

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.HMACSHA256.X86_64 (entered_frame_pc entered_frame_live)
open Crypto.Baseline (Region)

private def boot (s : Cpu) := execute setup (execute entry s)
private def scanned (bits stride : Nat) (s : Cpu) := execute (scanCode bits stride (2 ^ bits) 0) (boot s)

private structure PositiveTraceState (base : Val) (bits stride : Nat) (s : Cpu) : Prop where
  setupPC : (execute entry s).rip = base + 25#64
  bootPC : (boot s).rip = base + 41#64
  active : (boot s).ms = none
  pointer : (boot s).regs.get .rbx = s.regs.get .rdi
  bootReady : ScanReady bits stride 0 (boot s)
  scanPC : (scanned bits stride s).rip = base + 135#64
  scanStack : (scanned bits stride s).regs.get .rsp = (stackRegion s).base
  scanLive : (scanned bits stride s).ms = none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem positive_trace_state {base : Val} (bits stride : Nat) (s : Cpu) (pc : s.rip = base + 6#64)
    (live : s.ms = none) (legal : CodeCanonical base)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (length : s.regs.get .rsi = BitVec.ofNat 64 (2 ^ bits)) (size : s.regs.get .rdx = BitVec.ofNat 64 stride)
    (valid : (arena (s.regs.get .rdi) bits stride).Valid) (stackValid : (stackRegion s).Valid)
    (separate : (arena (s.regs.get .rdi) bits stride).Disjoint (stackRegion s)) (empty : stride ≠ 0) :
    PositiveTraceState base bits stride s := by
  have extent : 2 ^ bits * stride ≤ 2 ^ 64 := by
    change (s.regs.get .rdi).toNat + 2 ^ bits * stride ≤ 2 ^ 64 at valid
    omega
  let entered := execute entry s
  let ready := execute setup entered
  have init := entry_effect s pc live legal
  have nonzero : s.regs.get .rdx ≠ 0#64 := by
    rw [size]
    intro h
    have zero := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt strideFit, BitVec.toNat_zero] at zero
    exact empty zero
  have setupPC : entered.rip = base + 25#64 := by rw [init.pc, if_neg nonzero, pc, BitVec.add_assoc]; rfl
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

  refine ⟨setupPC, start, active, pointer, boot, ?_, scan.stack.trans stack, scan.live⟩
  change (execute (scanCode bits stride (2 ^ bits) 0) ready).rip = _
  rw [scan.pc, if_neg (Nat.ne_of_gt (Nat.two_pow_pos bits)), start, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem invocation_trace {base : Val} (bits stride : Nat) {s t : Cpu} (sPC : s.rip = base + 6#64) (tPC : t.rip = base + 6#64)
    (sLive : s.ms = none) (tLive : t.ms = none) (legal : CodeCanonical base)
    (sTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (tTarget : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (sLength : s.regs.get .rsi = BitVec.ofNat 64 (2 ^ bits)) (tLength : t.regs.get .rsi = BitVec.ofNat 64 (2 ^ bits))
    (sSize : s.regs.get .rdx = BitVec.ofNat 64 stride) (tSize : t.regs.get .rdx = BitVec.ofNat 64 stride)
    (valid : (arena (s.regs.get .rdi) bits stride).Valid) (sStack : (stackRegion s).Valid)
    (sSeparate : (arena (s.regs.get .rdi) bits stride).Disjoint (stackRegion s))
    (array : s.regs.get .rdi = t.regs.get .rdi) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    observations (invocationCode bits stride) s = observations (invocationCode bits stride) t := by
  have stackSame : stackRegion s = stackRegion t := by simp [stackRegion, stack]
  have tStack : (stackRegion t).Valid := stackSame ▸ sStack
  have tValid : (arena (t.regs.get .rdi) bits stride).Valid := array ▸ valid
  have tSeparate : (arena (t.regs.get .rdi) bits stride).Disjoint (stackRegion t) := by
    rw [← array, ← stackSame]
    exact sSeparate
  have aEntry := entry_effect s sPC sLive legal
  have bEntry := entry_effect t tPC tLive legal
  have aResult := serial_call bits stride s sPC sLive legal sTarget bitsFit strideFit multiple sLength sSize valid sStack sSeparate
  have bResult := serial_call bits stride t tPC tLive legal tTarget bitsFit strideFit multiple tLength tSize tValid tStack tSeparate
  have saved := save_trace (sPC.trans tPC.symm) sLive tLive stack
  have guardPC : (execute saveAndAllocate s).rip = (execute saveAndAllocate t).rip := by
    rw [save_outcome s sLive, save_outcome t tLive, entered_frame_pc, entered_frame_pc, sPC, tPC]
  have aGuard := aEntry.live
  have bGuard := bEntry.live
  rw [entry_partition, execute_append] at aGuard bGuard
  have guard := fragment_public entry_guard_checked guardPC aGuard bGuard
    (by rw [entry_guard_data, entry_guard_data])
  have first : observations entry s = observations entry t := by
    rw [entry_partition, observations_append, observations_append, saved, guard]
  by_cases empty : stride = 0
  · subst stride
    have lastPC : (execute entry s).rip = (execute entry t).rip := by
      rw [aEntry.pc, bEntry.pc, sPC, tPC, sSize, tSize]
    have lastStack := aEntry.stack.trans ((congrArg Region.base stackSame).trans bEntry.stack.symm)
    have aEnd := aResult.abi.live
    have bEnd := bResult.abi.live
    simp only [invocationCode, if_pos rfl, List.append_nil, execute_append] at aEnd bEnd
    have last := exit_trace lastPC aEntry.live bEntry.live lastStack aEnd bEnd
    rw [invocationCode, if_pos rfl, List.append_nil, observations_append, observations_append, first, last]
  · have a := positive_trace_state bits stride s sPC sLive legal bitsFit strideFit multiple sLength sSize valid sStack sSeparate empty
    have b := positive_trace_state bits stride t tPC tLive legal bitsFit strideFit multiple tLength tSize tValid tStack tSeparate empty
    have prep := fragment_public setup_checked (a.setupPC.trans b.setupPC.symm) a.active b.active
      (by rw [setup_data, setup_data])
    have extent : 2 ^ bits * stride ≤ 2 ^ 64 := by
      change (s.regs.get .rdi).toNat + 2 ^ bits * stride ≤ 2 ^ 64 at valid
      omega
    have scan := scan_trace (2 ^ bits) 0
      (by rw [if_neg (Nat.ne_of_gt (Nat.two_pow_pos bits))]; exact a.bootPC)
      (by rw [if_neg (Nat.ne_of_gt (Nat.two_pow_pos bits))]; exact b.bootPC)
      legal a.active b.active bitsFit strideFit (Nat.pos_of_ne_zero empty) multiple extent
      (by rwa [a.pointer]) (by rw [a.pointer, b.pointer, array]) (Nat.zero_add _) a.bootReady b.bootReady
    have lastStack := a.scanStack.trans ((congrArg Region.base stackSame).trans b.scanStack.symm)
    have aEnd := aResult.abi.live
    have bEnd := bResult.abi.live
    simp only [invocationCode, if_neg empty, execute_append] at aEnd bEnd
    have last := exit_trace (a.scanPC.trans b.scanPC.symm) a.scanLive b.scanLive lastStack aEnd bEnd
    simp only [boot, scanned] at scan last
    simp only [invocationCode, if_neg empty, observations_append, execute_append, first, prep, scan, last]

end Crypto.KzgBitReversal.X86_64
