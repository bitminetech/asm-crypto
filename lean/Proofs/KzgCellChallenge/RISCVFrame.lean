import Proofs.KzgCellChallenge.RISCVPrefixReplay
import Proofs.KzgChallenge.RISCVReady

set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.HMACSHA256.RISCV64 (enterCode enteredFrame write_of_grant prologueEvents)
open Crypto.ARM64.Imported (caller_region_write caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded checkFragment fragment_replay DataGrants)

private theorem saved_region {image : Image} {base : Addr} (c : Invocation image base) :
    (regionSlice (frame c.cpu) 480 112).base = c.cpu.reg 2#5 - 112#64 := by
  change c.cpu.reg 2#5 - 592#64 + 480#64 = _
  bv_omega

set_option maxHeartbeats 2000000 in
theorem prologue_grants {image : Image} {base : Addr} (c : Invocation image base) :
    DataGrants ((enterCode .key).map fun op => Op.core (.core op)) c.cpu := by
  apply Crypto.Kzg.Challenge.RISCV64.data_grants
  rw [Crypto.Kzg.Challenge.RISCV64.occurrences_lift, Crypto.HMACSHA256.RISCV64.enter_events]
  let sp := c.cpu.reg 2#5 - 112#64
  let region := regionSlice (frame c.cpu) 480 112
  have member : frame c.cpu ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  have subvalid := regionSlice_valid (frame c.cpu) 480 112 valid (by change _ ≤ 592; decide)
  have writable : c.cpu.mem.canWrite sp 112 = true := by
    change c.cpu.mem.canWrite (c.cpu.reg 2#5 - 112#64) 112 = true
    rw [← saved_region c]
    have grant := caller_region_write c.cpu.mem region subvalid
      (fun p hit => c.writable p ⟨_, member,
        regionSlice_inside _ _ _ valid (by change _ ≤ 592; decide) p hit⟩) 0 112 (by change _ ≤ 112; decide)
    simpa using grant
  have aligned : sp.toNat % 8 = 0 := by
    have h := Crypto.HMACSHA256.stackRegion_aligned _ 112 c.stackAligned (by decide)
      (by have := c.availableStack; omega)
    change sp.toNat % 16 = 0 at h
    omega
  intro event hit a presents kind
  simp only [prologueEvents, Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.spillEvents, Crypto.HMACSHA256.RISCV64.frameSlots,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at presents
    rcases presents with rfl | rfl
  all_goals try solve | change false = true at kind; contradiction
  all_goals
    simp only [if_pos True.intro, Nat.zero_add]
    apply write_of_grant aligned _ _ writable <;> decide

def frameCode : List Op := (enterCode .key).map fun op => Op.core (.core op)

theorem exact_frame (image : Image) : checkFragment image.chunks 0 frameCode = true := by
  cases image <;> decide +kernel

theorem frame_effect (s : CPU) : execute frameCode s = enteredFrame .key s := by
  let toOps := fun (ops : List Crypto.HMACSHA256.RISCV64.Op) => ops.map fun op => Op.core (.core op)
  have execute_lift (ops : List Crypto.HMACSHA256.RISCV64.Op) (t : CPU) :
      execute (toOps ops) t = Crypto.HMACSHA256.RISCV64.runOps ops t := by
    induction ops generalizing t with
    | nil => rfl
    | cons op rest ih =>
      change execute (toOps rest) (op.step t) = _
      rw [ih]
      rfl
  have effect := Crypto.HMACSHA256.RISCV64.enter_frame .key s
  rw [Crypto.HMACSHA256.RISCV64.runRange, Crypto.HMACSHA256.RISCV64.entered_decoded,
    Option.map_some] at effect
  exact (execute_lift _ s).trans (Option.some.inj effect)

theorem frame_path {image : Image} {base : Addr} (c : Invocation image base) :
    ∃ observed, Replay image.chunks base c.cpu frameCode observed (enteredFrame .key c.cpu) := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using c.pc
  obtain ⟨observed, ran⟩ := fragment_replay (exact_frame image) pc c.wrapper c.wrapper_grants (prologue_grants c)
  exact ⟨observed, frame_effect c.cpu ▸ ran⟩

theorem frame_view {image : Image} {base : Addr} (c : Invocation image base) :
    MemoryView c (enteredFrame .key c.cpu).mem := by
  have member : frame c.cpu ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) :=
    by simp [exclusive]
  have valid := c.geometry.valid _ (List.mem_append_right _ member)
  refine ⟨?_, ?_, ?_⟩
  · intro p
    rw [Crypto.HMACSHA256.RISCV64.enteredFrame_memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_perm _ _ _ _ _
  · rintro p ⟨r, listed, point⟩
    have outside : ¬(frame c.cpu).Contains p := fun hit => c.geometry.readWrite _ member _ listed p ⟨hit, point⟩
    have far := caller_outside_delta (frame c.cpu) valid p outside
    apply Crypto.HMACSHA256.RISCV64.enteredFrame_outside
    change 104 ≤ (p - (c.cpu.reg 2#5 - 112#64 + 0#64)).toNat
    rw [BitVec.add_zero, ← saved_region c]
    change 104 ≤ (p - ((frame c.cpu).base + BitVec.ofNat 64 480)).toNat
    change 592 ≤ (p - (frame c.cpu).base).toNat at far
    rw [Crypto.HMACSHA256.copy_offset_distance _ _ _ (by omega)]
    omega
  · intro p bytes allow
    rw [Crypto.HMACSHA256.RISCV64.enteredFrame_memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ allow

end Crypto.Kzg.CellChallenge.RISCV64
