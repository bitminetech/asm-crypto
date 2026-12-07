import Proofs.P256PointLoad.RISCVFrame
import Proofs.Poly1305.RISCV64MacStart
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.Generated.SailP256PointLoadDecode

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (Access Addr CPU MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (Op execute scalar loaded CodeGrants Replay checkFragment fragment_replay
  DataGrants dataEvents dataEvents_append data_grants_of_events callerEnter callerLeave caller_enter_data
  ScheduledExecution SailScheduleFacts)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

abbrev frameImage := PointLoadImage.RISCV64.instructions

theorem prologue_checked : checkFragment frameImage 0 (enter ++ setup ++ testTag) = true := by decide +kernel

theorem epilogue_checked : checkFragment frameImage 1012 leave = true := by decide +kernel

theorem prologue_events (s : CPU) : dataEvents (enter ++ setup ++ testTag) s =
    (frameSlots.map fun slot => Access.write (s.reg 2 - 240#64 + BitVec.ofNat 64 (128 + 8 * slot.index)) .double) ++
      [Access.read (s.reg 10) .byte] := by
  have frame : enter = callerEnter 128 := by decide +kernel
  have pure : ∀ state, dataEvents setup state = [] := fun _ => rfl
  have tag (state : CPU) : dataEvents testTag state = [Access.read (state.reg 18) .byte] := by
    change [Access.read (state.reg 18 + 0#64) .byte] = _
    rw [BitVec.add_zero]
  have input : (execute setup (execute enter s)).reg 18 = s.reg 10 := by
    rw [(setup_effect _).input]
    change (execute enter s).reg 10 = s.reg 10
    rw [enter_effect]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .finish s 10 (by decide)
  rw [dataEvents_append, dataEvents_append, pure, List.append_nil, execute_append, tag, input, frame, caller_enter_data]
  simp only [Crypto.Poly1305.RISCV64.reservedStack, Crypto.Poly1305.RISCV64.savedOffset]
  rfl

theorem prologue_replay {base : Addr} {s : CPU} (pc : s.pc = base)
    (code : loaded frameImage base s) (fetch : CodeGrants frameImage base s)
    (stack : ∀ slot ∈ frameSlots,
      (Access.write (s.reg 2 - 240#64 + BitVec.ofNat 64 (128 + 8 * slot.index)) .double).permitted s.mem = true)
    (key : (Access.read (s.reg 10) .byte).permitted s.mem = true) :
    ∃ events, Replay frameImage base s (enter ++ setup ++ testTag) events (tagDispatch s) := by
  apply fragment_replay prologue_checked (by simpa using pc) code fetch
  apply data_grants_of_events
  rw [prologue_events]
  intro event present
  rcases List.mem_append.mp present with save | input
  · obtain ⟨slot, member, rfl⟩ := List.mem_map.mp save
    exact stack slot member
  · exact (List.mem_singleton.mp input).symm ▸ key

private theorem reload_events (slots : List FrameSlot) (s : CPU)
    (distinct : ∀ slot ∈ slots, slot.register ≠ 2#5) :
    dataEvents
        (slots.map fun slot => scalar (.load .double slot.register 2 (BitVec.ofNat 64 (128 + 8 * slot.index))) 2) s =
      slots.map (fun slot => .read (s.reg 2 + BitVec.ofNat 64 (128 + 8 * slot.index)) .double) := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    let offset := BitVec.ofNat 64 (128 + 8 * slot.index)
    let load := scalar (.load .double slot.register 2 offset) 2
    have keep : (load.step s).reg 2 = s.reg 2 := by
      change ((s.advance 2).put slot.register _).reg 2 = _
      rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Crypto.RISCV64.Reg) ≠ 0)]
      have distinctSlot : (2 : Crypto.RISCV64.Reg) ≠ slot.register := Ne.symm (distinct slot List.mem_cons_self)
      simp only [if_neg distinctSlot, Crypto.RISCV64.reg_advance]
    change Access.read (s.reg 2 + offset) .double :: dataEvents _ (load.step s) = _
    rw [ih _ (fun q member => distinct q (List.mem_cons_of_mem _ member)), keep]
    rfl

theorem epilogue_events (s : CPU) : dataEvents leave s =
    frameSlots.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 (128 + 8 * slot.index)) .double) := by
  have shape : leave = (frameSlots.map fun slot =>
      scalar (.load .double slot.register 2 (BitVec.ofNat 64 (128 + 8 * slot.index))) 2) ++
        [scalar (.addi 2 2 240) 2, scalar .ret 2] := by decide +kernel
  rw [shape, dataEvents_append, reload_events _ _ (by decide +kernel)]
  rfl

theorem epilogue_replay {base : Addr} {s : CPU} (pc : s.pc = base + 1012#64)
    (code : loaded frameImage base s) (fetch : CodeGrants frameImage base s)
    (stack : ∀ slot ∈ frameSlots,
      (Access.read (s.reg 2 + BitVec.ofNat 64 (128 + 8 * slot.index)) .double).permitted s.mem = true) :
    ∃ events, Replay frameImage base s leave events (execute leave s) := by
  apply fragment_replay epilogue_checked pc code fetch
  apply data_grants_of_events
  rw [epilogue_events]
  intro event present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  exact stack slot member

theorem frame_schedule_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
    {s out : CPU} {ops : List Op} {events : List (List Access)} {machine : Machine}
    (run : ScheduledExecution frameImage base env tick s ops events out)
    (facts : SailScheduleFacts frameImage base env tick s ops)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick machine s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree machine actual := by
  have valid : (frameImage.all fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any validPoly) = true :=
    by decide +kernel
  exact run.to_sail facts valid (fun m n profile span =>
    p256pointloadDecodeAtStarts m profile n (by
      rw [← Option.some.inj p256pointloadDecodeStartsComplete, List.mem_range]
      exact span)) board state

end Crypto.P256.PointLoad.RISCV64
