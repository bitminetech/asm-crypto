import Proofs.X25519.X86MaskReplay
import Proofs.X25519.X86LocalControls
import Proofs.X25519.X86NestedReplay

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Ladder.ARM64 (workSite workAt)

theorem WorkCalls.before_latch {base : Val} {a : Authority} {s out : Cpu} {idx n : Nat}
    (run : WorkCalls base a idx n s out) (start : s.rip = base + BitVec.ofNat 64 (fieldPC idx)) :
    out.rip = base + BitVec.ofNat 64 (fieldPC (idx + n)) := by
  induction run with
  | nil => exact start
  | @cons index count first mid out inside call _ ih =>
    have e := work_location ⟨index, inside⟩
    have next : mid.rip = base + BitVec.ofNat 64 (fieldPC (index + 1)) := by
      rw [call.effect.pc, BitVec.add_assoc, ← BitVec.ofNat_add, e.2]
    simpa only [Nat.add_assoc, Nat.add_comm 1 count] using ih next

theorem WorkCalls.granted {base : Val} {a : Authority} {s out : Cpu} {idx n : Nat}
    (run : WorkCalls base a idx n s out) (ready : WorkReady base a s) : WorkReady base a out := by
  induction run with
  | nil => exact ready
  | cons _ call _ ih => exact ih (call.effect.ready ready)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem RoundRun.replayed {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu}
    {key : Nat} {i : Fin 255} {prior : Bool}
    (run : RoundRun base a s out key i prior) (entry : LoopStart base a key i prior s)
    (code : ImageScope base scope) :
    ∃ events, NativeReplay base scope a s events out := by
  have limb : s.readMem .q (limbAddress s i.val) = scalarLimb key (i.val / 64) :=
    entry.words ⟨i.val / 64, by have := i.isLt; omega⟩
  have start := native_mask entry.pc entry.ready code.main key i prior entry.index entry.bit limb
  let masked := execute swapMaskCode s
  obtain ⟨_, _, sp, mem, live, atMask⟩ := swap_mask_effect s entry.ready.live key i prior entry.index entry.bit limb
  have liveMask : WorkReady base a masked := entry.ready.same_state mem sp live
  have maskPC : masked.rip = base + BitVec.ofNat 64 (prepareOffset 0) := by
    rw [show masked.rip = _ from atMask, entry.pc, BitVec.add_assoc]
    rfl
  obtain ⟨swapped, worked, exchanges, operations, closed⟩ := run.parts
  obtain ⟨_, first⟩ := exchanges.native rfl rfl rfl maskPC liveMask code
  have middlePC : swapped.rip = base + 303#64 := by
    rw [exchanges.pc, BitVec.add_assoc]
    rfl
  have remember := native_remember middlePC exchanges.granted code.main
  let head := step rememberBit swapped
  have reference : head = _ := remember_effect swapped exchanges.granted.live
  have authority : WorkReady base a head := by
    have memEq : head.mem = swapped.mem := by rw [reference]
    have stackEq : head.regs.get GPR.rsp = swapped.regs.get GPR.rsp := by
      rw [reference, Regs.get_set_ne _ _ _ _ (by decide)]
    have liveEq : head.ms = swapped.ms := by rw [reference]
    exact exchanges.granted.same_state memEq stackEq (liveEq.trans exchanges.granted.live)
  have begin : head.rip = base + BitVec.ofNat 64 (fieldPC 0) := by
    rw [reference]
    change swapped.rip + 3 = _
    rw [middlePC, BitVec.add_assoc]
    rfl
  obtain ⟨_, work⟩ := operations.native begin authority code
  have reached : worked.rip = base + 799#64 := operations.before_latch begin
  have latch := native_latch reached (operations.granted authority) code.main
  rw [closed]
  exact ⟨_, start.append (first.append (remember.append (work.append latch)))⟩

theorem LoopRun.replayed {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu}
    {key n : Nat} {prior last : Bool}
    (run : LoopRun base a key n prior s last out) (fits : n < 255)
    (entry : LoopStart base a key ⟨n, fits⟩ prior s) (code : ImageScope base scope) :
    ∃ events, NativeReplay base scope a s events out := by
  induction run with
  | last round => exact round.replayed entry code
  | @more n prior endBit s middle out fit first tail ih =>
    obtain ⟨_, head⟩ := first.replayed entry code
    have positive : 0 < n + 1 := by omega
    have midStart : LoopStart base a key ⟨n, by omega⟩ (key.testBit (n + 1)) middle :=
      ⟨by simpa only [if_pos positive] using first.pc, first.count.trans (count_down n fit),
        first.previousBit, first.ready, fun j => (first.keeps_scalar j).trans (entry.words j)⟩
    obtain ⟨_, rest⟩ := ih (by omega) midStart
    exact ⟨_, head.append rest⟩


end Crypto.X25519.Ladder.X86_64
