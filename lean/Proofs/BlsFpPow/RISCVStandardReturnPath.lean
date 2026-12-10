import Proofs.BlsFpPow.RISCVStandardProductGrants
import Proofs.BlsFpPow.RISCVStandardReturnCode
import Proofs.BlsFpPow.RISCVStandardImages

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement OperandMemory)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)

private theorem saved_window {base : Addr} (c : Invocation base) : Window (saveArea c.cpu) :=
  c.stackWindow.slice 896 112 (by decide) (by change 896 + 112 ≤ 1008; decide) (by decide)

set_option maxRecDepth 16000 in
theorem frame_lane_place {base : Addr} {c : Invocation base} {s : CPU} (stack : s.reg 2#5 = localBase c.cpu) (lane : FrameSlot) :
    restoreAddress s lane = (saveArea c.cpu).base + BitVec.ofNat 64 (8 * lane.index) := by
  rw [restoreAddress, stack, BitVec.ofNat_add, ← BitVec.add_assoc]
  have lo : localBase c.cpu + BitVec.ofNat 64 816 = (saveArea c.cpu).base := by
    change c.cpu.reg 2#5 - 928#64 + 816#64 = c.cpu.reg 2#5 - 1008#64 + 896#64
    bv_omega
  exact congrArg (fun a : Addr => a + BitVec.ofNat 64 (8 * lane.index)) lo

private theorem reload_lanes {base : Addr} (c : Invocation base) (lanes : List FrameSlot) (s : CPU) (off : Nat)
    (fits : off + 4 * lanes.length ≤ 474) (aligned : off % 2 = 0)
    (harmless : ∀ lane ∈ lanes, lane.index < 13 ∧ lane.register ≠ 2#5)
    (pc : s.pc = base + BitVec.ofNat 64 off) (stackAt : s.reg 2#5 = localBase c.cpu)
    (read : ∀ p, (fullStack c.cpu).Contains p → s.mem.canRead p 1 = true)
    (placed : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem) :
    operandsAllowed base (lanes.map reload) off s := by
  induction lanes generalizing s off with
  | nil => trivial
  | cons head tail ih =>
    let step := (reload head).step s
    have headGood := harmless head List.mem_cons_self
    have come : off + 4 ≤ byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
      have within : off + 4 ≤ 474 := by simp at fits; omega
      exact within.trans (by decide +kernel)
    have canFetch := fetch_permission placed pc c.codeAligned aligned come
    have readFrame (p : Addr) (belongs : (saveArea c.cpu).Contains p) : s.mem.canRead p 1 = true :=
      read p (regionSlice_inside _ _ _ c.stack_valid (by change 896 + 112 ≤ 1008; decide) p belongs)
    have laneRead := (saved_window c).readable _ _ readFrame (8 * head.index) (by omega)
      (by change 8 * head.index + 8 ≤ 112; have := headGood.1; omega)
    have rights : OperandMemory s ((reload head).accesses s) := by
      change OperandMemory s [.fetch s.pc 4, .read (restoreAddress s head) .double]
      rw [frame_lane_place (c := c) stackAt head]
      exact fetch_load canFetch laneRead.1 laneRead.2
    have nextPC : step.pc = base + BitVec.ofNat 64 (off + 4) := by
      rw [show step = _ from reload_effect s head]
      change s.pc + 4#64 = _
      rw [pc, BitVec.add_assoc, BitVec.ofNat_add]
    have stack : step.reg 2#5 = s.reg 2#5 := by
      rw [show step = _ from reload_effect s head, Crypto.RISCV64.reg_put,
        if_neg (by decide : (2#5 : Reg) ≠ 0), if_neg (Ne.symm headGood.2), Crypto.RISCV64.reg_advance]
    have mem : step.mem = s.mem := by rw [show step = _ from reload_effect s head]; rfl
    refine ⟨pc, rights, ?_⟩
    apply ih step (off + 4) (by simp at fits; omega) (by omega)
      (fun q h => harmless q (List.mem_cons_of_mem _ h)) nextPC
      (stack.trans stackAt) (fun p h => mem.symm ▸ read p h) (mem.symm ▸ placed)

set_option maxRecDepth 16000 in
theorem epilogue_path {base : Addr} (c : Invocation base) {s : CPU}
    (stack : s.reg 2#5 = localBase c.cpu)
    (read : ∀ p, (fullStack c.cpu).Contains p → s.mem.canRead p 1 = true)
    (pc : s.pc = base + BitVec.ofNat 64 422) (images : Images base s) :
    Serial base s (observations epilogue s) (execute epilogue s) := by
  let ready := execute (frameSlots.map reload) s
  let ending := release.step ready
  have readGrant := reload_lanes c frameSlots s 422 (by decide) (by decide) (by decide +kernel)
    pc stack read images.wrapPlacement
  have ⟨pcReady, memReady, _⟩ := reload_frame_fields frameSlots s (by decide +kernel)
  have p : ready.pc = base + BitVec.ofNat 64 474 := by
    rw [pcReady, pc, BitVec.add_assoc]
    rfl
  have releaseShape : FetchLinear release := ⟨⟨fun _ => rfl, by decide⟩, fun _ => rfl, fun _ => rfl⟩
  have placed : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base ready.mem := memReady.symm ▸ images.wrapPlacement
  have releaseGrant := fetch_one c p (by decide) (by decide +kernel) placed releaseShape.toFetchOnly
  have q : ending.pc = base + BitVec.ofNat 64 478 := by rw [releaseShape.pc, p, BitVec.add_assoc]; rfl
  have handoff : FetchOnly leave := ⟨fun _ => rfl, by decide⟩
  have returnGrant := fetch_one c q (by decide) (by decide +kernel) ((releaseShape.memory ready).symm ▸ placed) handoff
  have all : operandsAllowed base epilogue 422 s :=
    operands_append base (frameSlots.map reload) [release, leave] 422 s ⟨readGrant, p, releaseGrant, q, returnGrant, trivial⟩
  exact checked_fragment epilogue_layout images.wrapper images.wrapPlacement all

end Crypto.BlsFpPow.RISCV64.Standard
