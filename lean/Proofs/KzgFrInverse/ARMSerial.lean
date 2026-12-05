import Proofs.KzgFrInverse.ARMInvocation

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64
  (frameMem read64_eq_of_cells restoreCode savedRegister writeWords_canRead writeWords_outside writeWords_word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open EthLib.Cryptography.Bls (Fr)

def serial (s : State) : State := runDecoded (restoreCode 96#64) (powerResult (enteredPower s))

namespace Invocation

variable {base : Word} (c : Invocation base)

theorem outer_frame {mid : State} (result : PowerResult base (enteredPower c.cpu) mid)
    (p : Word) (saved : (inverseSave c.cpu).Contains p) : mid.mem.cells p = (frameMem c.cpu 96).cells p := by
  have apart : (localArea (enteredPower c.cpu)).Disjoint (inverseSave c.cpu) := by
    rw [inner_base]
    exact subregions_disjoint c.stack (by change 256 ≤ 256; decide) (by decide)
  have notStack : ¬(localArea (enteredPower c.cpu)).Contains p := fun h => apart p ⟨h, saved⟩
  have dst : outputArea (enteredPower c.cpu) = outputArea c.cpu :=
    congrArg (fun x => (⟨x, 32⟩ : Region)) (power_entry_registers c.cpu).2.2.2.2.1
  have within := subregion_member c.stack (by change 256 ≤ 256; decide) saved
  have notResult : ¬(outputArea (enteredPower c.cpu)).Contains p := by
    rw [dst]
    exact fun there => c.stackOutput p ⟨within, there⟩
  exact (result.frame p notStack notResult).trans (congrArg (fun m : Arm64.Memory => m.cells p)
    (power_entry_registers c.cpu).2.2.1)

private theorem saved_byte (i : Fin 12) (j : Fin 8) :
    (inverseSave c.cpu).Contains ((c.cpu.sp - 96#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [← save_base, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.save_valid _ (by
    change 8 * i.val + j.val < 96
    have := i.isLt; have := j.isLt
    omega)

theorem restored {mid : State} (result : PowerResult base (enteredPower c.cpu) mid) :
    Restoration c.cpu mid := by
  have sp : mid.sp = c.cpu.sp - 96#64 := result.sp.trans (power_entry_registers c.cpu).2.2.2.1
  refine ⟨sp, ?_, ?_, ?_⟩
  · unfold State.spAligned
    rw [sp, c.ownStackAligned]
    rfl
  · intro i
    rw [sp, canRead_cells_eq mid.mem (frameMem c.cpu 96) _ _
      (fun j bound => c.outer_frame result _ (c.saved_byte i ⟨j,bound⟩))]
    apply writeWords_canRead
    rw [← save_base]
    exact caller_region_read _ _ c.save_valid
      (fun p h => c.stackRead p (subregion_member c.stack (by change 256 ≤ 256; decide) h)) _ _
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
  · intro i
    rw [sp]
    have same := read64_eq_of_cells ((c.cpu.sp - 96#64) + BitVec.ofNat 64 (8 * i.val))
      (fun j => c.outer_frame result _ (c.saved_byte i j))
    exact same.trans (writeWords_word c.cpu.mem (c.cpu.sp - 96#64)
      (fun j => c.cpu.readReg64 (savedRegister j)) 12 i.val i.isLt (by decide))

end Invocation

structure SerialResult {base : Word} (c : Invocation base) (out : State) : Prop where
  path : ∃ events, LinkedExecution (imageAt base) c.cpu events out
  returnPC : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  status : out.status = .Running
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  frame : ∀ p, ¬(totalStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  value : (readLimbs out.mem (c.cpu.readReg64 .x0)).value =
    encodeValue (Fr.inverse (decodeValue (readLimbs c.cpu.mem (c.cpu.readReg64 .x1)).value))

attribute [local irreducible] powerResult enteredPower

set_option maxHeartbeats 700000 in
set_option maxRecDepth 8192 in
theorem finish_inverse {base : Word} (c : Invocation base) {mid : State}
    (result : PowerResult base (enteredPower c.cpu) mid) :
    SerialResult c (runDecoded (restoreCode 96#64) mid) := by
  let entered := enteredPower c.cpu
  have restore := c.restored result
  obtain ⟨ret, stack, memory, live, registers⟩ := restore_effect restore
  obtain ⟨a, main⟩ := c.enter
  obtain ⟨b, center⟩ := result.path
  have pc : mid.pc = base + BitVec.ofNat 64 0x24 := by
    rw [result.pc]
    have link : entered.readReg64 .lr = c.cpu.pc + 36#64 := (power_entry_registers c.cpu).2.2.2.2.2.2.2
    rw [link, c.pc]
  have loaded := (main.append center).keeps_code c.code
  have done : (runDecoded (restoreCode 96#64) mid).status = .Running := live.trans result.status
  obtain ⟨k, tail⟩ := fragment_replay inverse_exit_fetched pc loaded done
  have last := replay_linked (imageAt := imageAt base) (routine := Image.inverse) tail
    (checkStraightLine_permitted inverse_exit_fetched)
  refine ⟨⟨(a ++ b) ++ k, (main.append center).append last⟩, ret, stack, done, registers, ?_, ?_⟩
  · intro p outside distinct
    have inner : ¬(localArea entered).Contains p := by
      rw [inner_base]
      exact fun h => outside (subregion_member c.stack (by change 160 ≤ 256; decide) h)
    have outer : ¬(inverseSave c.cpu).Contains p :=
      fun h => outside (subregion_member c.stack (by change 256 ≤ 256; decide) h)
    have dst : outputArea entered = outputArea c.cpu :=
      congrArg (fun x => (⟨x, 32⟩ : Region)) (power_entry_registers c.cpu).2.2.2.2.1
    have extent := caller_outside_delta _ c.save_valid p outer
    rw [save_base] at extent
    change (runDecoded (restoreCode 96#64) mid).mem.cells p = _
    have current := congrArg (fun m : Arm64.Memory => m.cells p) memory
    have fromPower := result.frame p inner (dst.symm ▸ distinct)
    have enteredMem : entered.mem = frameMem c.cpu 96 := (power_entry_registers c.cpu).2.2.1
    have fromFrame := congrArg (fun m : Arm64.Memory => m.cells p) enteredMem
    exact current.trans (fromPower.trans (fromFrame.trans
      (writeWords_outside c.cpu.mem (c.cpu.sp - 96#64) (fun i => c.cpu.readReg64 (savedRegister i)) 12 p extent)))
  · have src : entered.readReg64 .x1 = c.cpu.readReg64 .x1 := (power_entry_registers c.cpu).2.2.2.2.2.1
    have dst : entered.readReg64 .x0 = c.cpu.readReg64 .x0 := (power_entry_registers c.cpu).2.2.2.2.1
    have values := c.limbs_after_save (sourceArea c.cpu) c.source c.stackSource (by change 32 ≤ 32; decide)
    let readValue := fun (m : Arm64.Memory) (p : Word) => (readLimbs m p).value
    have sameOutput : readValue (runDecoded (restoreCode 96#64) mid).mem (c.cpu.readReg64 .x0) =
        readValue mid.mem (entered.readReg64 .x0) := congrArg₂ readValue memory dst.symm
    have sameInput : readValue entered.mem (entered.readReg64 .x1) =
        readValue c.cpu.mem (c.cpu.readReg64 .x1) :=
      (congrArg (readValue entered.mem) src).trans (congrArg Crypto.P256.ModAdd.Words.value values)
    exact sameOutput.trans (result.value.trans (congrArg (fun w => encodeValue (Fr.inverse (decodeValue w))) sameInput))

theorem serial_result {base : Word} (c : Invocation base) : SerialResult c (serial c.cpu) :=
  finish_inverse c (run_power c.inner_inputs)

end Crypto.Kzg.FrInverse.ARM64
