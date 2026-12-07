import Proofs.BlsG2Compress.RISCVInvocation
import Proofs.BlsG2Compress.RISCVHead
import Proofs.AES128CTR.RISCV64CallerData

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations caller_enter_data data_grants_append)
open Crypto.Poly1305.RISCV64 (callerEnter CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot allPerm_eq_of_perm within_scope)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded checkFragment fragment_replay)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.Keccak256 (byteLength)

abbrev runDecoded := Crypto.P256.ModAdd.RISCV64.execute

theorem wrapper_segments : checkFragment riscvInstructions 0 capture = true ∧
    checkFragment riscvInstructions 32 scanStart = true ∧ checkFragment riscvInstructions 56 mark = true ∧
    checkFragment riscvInstructions 100 emit = true ∧ checkFragment riscvInstructions 120 finish = true := by
  decide +kernel

theorem wrapper_calls (child : Callee) :
    checkFragment riscvInstructions (child.offset - child.argumentBytes) child.segment = true := by
  cases child <;> decide +kernel

theorem keep_wrapper {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay riscvInstructions base s events t) (mapped : Loaded riscvInstructions base s.mem)
    (entry : CodeGrants riscvInstructions base s) : Loaded riscvInstructions base t.mem ∧ CodeGrants riscvInstructions base t := by
  induction run with
  | nil => exact ⟨mapped, entry⟩
  | @step s t op events _ grants _ ih =>
    have keep := allPerm_eq_of_perm (op.permissions s) (·.x) base (byteLength riscvInstructions)
    apply ih
    · intro i fits
      have enabled := (allPerm_true_iff _ _ _ _).mp entry.executable i fits
      have same := op.protected_cell s (base + BitVec.ofNat 64 i) grants (by simp [enabled])
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (mapped i fits)
    · exact ⟨entry.align, by simpa only [Arm64.Memory.canExec, keep] using entry.executable⟩

theorem stage_read {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay riscvInstructions base s events t) (p : Addr)
    (allowed : s.mem.canRead p 1 = true) : t.mem.canRead p 1 = true := by
  induction run with
  | nil => exact allowed
  | @step s t op trace _ _ _ ih =>
    have start : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using allowed
    have keep := Op.permitted_after op s (.read p .byte) start
    exact ih (by simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using keep)

private theorem frame_align {base : Addr} (c : Invocation base) : (frame c.cpu).base.toNat % 8 = 0 := by
  have stable := frame_base_end (c.cpu.reg 2#5) 1968 c.stackAvailable
  have aligned := c.alignedStack
  change (c.cpu.reg 2#5 - 1968#64).toNat % 8 = 0
  omega

private theorem capture_grants {base : Addr} (c : Invocation base) : DataGrants capture c.cpu := by
  rw [capture, data_grants_append]
  refine ⟨caller_enter_data c.cpu 208 ?_, ⟨rfl, rfl, True.intro⟩⟩
  intro slot present
  have range : slot.index < 13 := by
    have checked : frameSlots.all (fun a => decide (a.index < 13)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp checked slot present)
  have target : reservedStack c.cpu 208 + savedOffset 208 slot = (frame c.cpu).base + BitVec.ofNat 64 (1856 + 8 * slot.index) := by
    change c.cpu.reg 2#5 - 320#64 + BitVec.ofNat 64 (208 + 8 * slot.index) =
      c.cpu.reg 2#5 - 1968#64 + BitVec.ofNat 64 (1856 + 8 * slot.index)
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  rw [target]
  exact Crypto.BlsFp2Inverse.RISCV64.range_write (frame_valid c) (frame_align c) c.writeFrame _
    (by omega) (by change 1856 + 8 * slot.index + 8 ≤ 1968; omega)

def headEnd (s : CPU) := marked (scanned (scanReady (captured s)))

theorem head_cursor {base : Addr} (c : Invocation base) : Cursor base c.cpu (headEnd c.cpu) 66 := by
  have cap := capture_effect c.cpu
  have setup := scan_prepared (captured c.cpu)
  have fold := scan_finished (captured c.cpu)
  have flag := mark_effect (scanned (scanReady (captured c.cpu)))
  refine ⟨?_, flag.sp.trans (fold.stack.trans (setup.sp.trans cap.stack)),
    flag.input.trans (fold.output.trans (setup.input.trans cap.input)),
    flag.output.trans (fold.input.trans (setup.output.trans cap.output))⟩
  change (marked (scanned (scanReady (captured c.cpu)))).pc = _
  rw [flag.pc, fold.pc, if_neg (by decide : (12 : Nat) ≠ 0), setup.pc, cap.pc, c.atEntry]
  simp only [BitVec.add_assoc]
  rfl

set_option maxRecDepth 19680 in
set_option maxHeartbeats 7000000 in
theorem head_replay {base : Addr} (c : Invocation base) :
    Replay riscvInstructions base c.cpu
      ((observations capture c.cpu ++ observations scanStart (captured c.cpu)) ++
       observations (scanCode 12) (scanReady (captured c.cpu)) ++ observations mark (scanned (scanReady (captured c.cpu))))
      (headEnd c.cpu) := by
  have cap := capture_effect c.cpu
  have setup := scan_prepared (captured c.cpu)
  have final := scan_finished (captured c.cpu)
  have reset : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.atEntry
  have enter := fragment_replay wrapper_segments.1 reset (c.loaded .wrapper) (code_grant c .wrapper) (capture_grants c)
  obtain ⟨m1, right1⟩ := keep_wrapper enter (c.loaded .wrapper) (code_grant c .wrapper)
  have setupPC : (captured c.cpu).pc = base + BitVec.ofNat 64 32 := by rw [cap.pc, c.atEntry]
  have prepare := fragment_replay wrapper_segments.2.1 setupPC m1 right1 (show DataGrants scanStart (captured c.cpu) from ⟨rfl, rfl, rfl, trivial⟩)
  have before := replay_append enter prepare
  obtain ⟨m2, right2⟩ := keep_wrapper prepare m1 right1
  have atLoop : (scanReady (captured c.cpu)).pc = base + 40#64 := by rw [setup.pc, setupPC, BitVec.add_assoc]; rfl
  let started := scanReady (captured c.cpu)
  have readGrant (i : Nat) (fit : i < 12) :
      (Access.read (started.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted started.mem = true := by
    change (Access.read ((scanReady (captured c.cpu)).reg 29#5 + BitVec.ofNat 64 (8 * i))
      .double).permitted (scanReady (captured c.cpu)).mem = true
    rw [setup.cursor, cap.input, BitVec.add_assoc, ← show BitVec.ofNat 64 192 = 192#64 from rfl, ← BitVec.ofNat_add]
    apply Crypto.BlsFp2Inverse.RISCV64.range_read c.inputWindow.extent c.inputWindow.aligned
      (fun p hit => stage_read before p (c.readInput p hit)) _
    · omega
    · change 192 + 8 * i + 8 ≤ 288
      omega
  have scan := loop_native base (scanReady (captured c.cpu)) 12 (by decide) atLoop setup.count m2 right2 readGrant
  obtain ⟨m3, right3⟩ := keep_wrapper scan m2 right2
  have atMark : (scanned (scanReady (captured c.cpu))).pc = base + BitVec.ofNat 64 56 := by
    rw [final.pc, if_neg (by decide : (12 : Nat) ≠ 0), atLoop, BitVec.add_assoc]
    rfl
  have tag := fragment_replay wrapper_segments.2.2.1 atMark m3 right3
    (show DataGrants mark (scanned (scanReady (captured c.cpu))) from ⟨rfl, rfl, rfl, trivial⟩)
  exact replay_append (replay_append before scan) tag

end Crypto.BlsG2Compress.RISCV64
