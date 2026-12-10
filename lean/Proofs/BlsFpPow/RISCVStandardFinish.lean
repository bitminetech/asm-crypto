import Proofs.BlsFpPow.RISCVStandardReturnPath
import Proofs.BlsFpPow.RISCVStandardStatus

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index)
open Crypto.Poly1305.RISCV64 (align_link)

private theorem saved_original {base : Addr} (c : Invocation base) {s : CPU} (ready : StatusReady c s) (i : Fin 13) :
    s.mem.read64 (restoreAddress s (frameSlot i.val)) = c.cpu.reg (frameSlot i.val).register := by
  rw [frame_lane_place (c := c) ready.stack, frameSlot_index i]
  have valid : (saveArea c.cpu).Valid := regionSlice_valid _ _ _ c.stack_valid (by change 896 + 112 ≤ 1008; decide)
  rw [ready.saved.word valid _ (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)]
  unfold savedImage saveArea Crypto.HMACSHA256.regionSlice fullStack Crypto.HMACSHA256.stackRegion
  have address : c.cpu.reg 2#5 - 1008#64 + BitVec.ofNat 64 896 = savedBase c.cpu := by
    change c.cpu.reg 2#5 - 1008#64 + 896#64 = c.cpu.reg 2#5 - 112#64
    bv_omega
  rw [address]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

structure Returned {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  mem : out.mem = s.mem

private theorem leave_effect (s : CPU) : leave.step s = {s with pc := s.reg 1#5 &&& ~~~(1 : Addr)} := rfl

private theorem return_fields {base : Addr} (c : Invocation base) (s t : CPU)
    (link : t.reg 1#5 = c.cpu.reg 1#5) (stack : t.reg 2#5 = c.cpu.reg 2#5)
    (saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register)
    (memory : t.mem = s.mem) : Returned c s (leave.step t) := by
  rw [leave_effect]
  refine ⟨?_, stack, saved, memory⟩
  change t.reg 1#5 &&& ~~~(1 : Addr) = _
  rw [link]
  exact align_link _ c.linkAligned

private theorem release_saved (s : CPU) (i : Fin 13) :
    (release.step s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  have checked : ∀ i : Fin 13, (frameSlot i.val).register ≠ (0 : Reg) ∧ (frameSlot i.val).register ≠ 2#5 := by decide +kernel
  change ((s.advance 4).put 2#5 (s.reg 2#5 + 928#64)).reg (frameSlot i.val).register = _
  rw [Crypto.RISCV64.reg_put, if_neg (checked i).1, if_neg (checked i).2, Crypto.RISCV64.reg_advance]

private theorem release_stack (s : CPU) : (release.step s).reg 2#5 = s.reg 2#5 + 928#64 := by
  change ((s.advance 4).put 2#5 (s.reg 2#5 + 928#64)).reg 2#5 = _
  rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0), if_pos rfl]

private theorem release_memory (s : CPU) : (release.step s).mem = s.mem := rfl

private theorem execute_tail (prefixOps : List Op) (s : CPU) :
    execute (prefixOps ++ [release, leave]) s = leave.step (release.step (execute prefixOps s)) := by
  simp only [execute, List.foldl_append, List.foldl_cons, List.foldl_nil]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem epilogue_result {base : Addr} (c : Invocation base) {s : CPU} (ready : StatusReady c s) :
    Returned c s (execute epilogue s) := by
  let restored := execute (frameSlots.map reload) s
  let released := release.step restored
  have code : execute epilogue s = leave.step released := execute_tail (frameSlots.map reload) s
  have ⟨_, stored, stack⟩ := reload_frame_fields frameSlots s
    (by decide +kernel : ∀ lane ∈ frameSlots, lane.register ≠ 2#5)
  have saved (i : Fin 13) : restored.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register :=
    (reload_frame_word s i).trans (saved_original c ready i)
  have restoredAfterRelease (i : Fin 13) : released.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register :=
    (release_saved restored i).trans (saved i)
  have returnAddress : released.reg 1#5 = c.cpu.reg 1#5 := restoredAfterRelease 0
  have returnedStack : released.reg 2#5 = c.cpu.reg 2#5 := by
    rw [release_stack restored, stack, ready.stack]
    exact BitVec.sub_add_cancel _ _
  have mem : released.mem = s.mem := (release_memory restored).trans stored
  rw [code]
  exact return_fields c s released returnAddress returnedStack restoredAfterRelease mem

attribute [local irreducible] execute
private theorem release_status (s : CPU) : (release.step s).reg 10#5 = s.reg 10#5 := by
  change ((s.advance 4).put 2#5 (s.reg 2#5 + 928#64)).reg 10#5 = _
  rw [Crypto.RISCV64.reg_put, if_neg (by decide : (10#5 : Reg) ≠ 0),
    if_neg (by decide : (10#5 : Reg) ≠ 2#5), Crypto.RISCV64.reg_advance]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem epilogue_status (s : CPU) : (execute epilogue s).reg 10#5 = s.reg 10#5 := by
  have code : execute epilogue s = leave.step (release.step (execute (frameSlots.map reload) s)) :=
    execute_tail (frameSlots.map reload) s
  have kept := reload_keeps frameSlots s 10#5 (by decide +kernel)
  rw [code, leave_effect]
  exact (release_status _).trans kept

end Crypto.BlsFpPow.RISCV64.Standard
