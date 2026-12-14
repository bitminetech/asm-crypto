import Proofs.Secp256k1ModPow.X86InvocationGeometry
import Proofs.Secp256k1ModPow.X86RoundGrants

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.P256.ModMul.X86_64 (readLimbs)

namespace Invocation
variable {base : Val} (c : Invocation base)

theorem input_slot_inside (p : Val) (h : (inputSlot (opened c.cpu)).Contains p) : (stack c.cpu).Contains p :=
  c.area_inside p (regionSlice_inside _ 56 32 c.opened_layout.area (by change 88 ≤ 152; decide) p h)

theorem result_slot_inside (p : Val) (h : (resultSlot (opened c.cpu)).Contains p) : (stack c.cpu).Contains p :=
  c.area_inside p (regionSlice_inside _ 88 32 c.opened_layout.area (by change 120 ≤ 152; decide) p h)

theorem copies_separated : CopySeparation (opened c.cpu) := by
  let s := opened c.cpu
  have table_bytes (i : Nat) (h : i < 4) (j : Fin 8) :
      (constants c.cpu).Contains (s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val) := by
    rw [c.opened_state.table, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.config.extent _ (by
      change 40 + 8 * i + j.val < 104
      have := j.isLt
      omega)
  constructor
  · intro i fits j
    let p := s.regs.get .rdi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
    have src : (input c.cpu).Contains p := by
      dsimp only [p, s]
      rw [c.opened_state.input, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.source.extent _ (by
        change 8 * i + j.val < 32
        have := j.isLt
        omega)
    have away : ¬(inputSlot s).Contains p := fun h => c.frameInput p ⟨c.input_slot_inside p h, src⟩
    have delta := caller_outside_delta _ c.opened_layout.input_valid p away
    rw [input_slot_base] at delta
    exact delta
  · intro i fits j
    let p := s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val
    have away : ¬(inputSlot s).Contains p := fun h => c.frameTable p ⟨c.input_slot_inside p h, table_bytes i fits j⟩
    have delta := caller_outside_delta _ c.opened_layout.input_valid p away
    rw [input_slot_base] at delta
    exact delta
  · intro i fits j
    let p := s.regs.get .r12 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val
    have away : ¬(resultSlot s).Contains p := fun h => c.frameTable p ⟨c.result_slot_inside p h, table_bytes i fits j⟩
    have delta := caller_outside_delta _ c.opened_layout.result_valid p away
    rw [result_slot_base] at delta
    exact delta

def loopStart : Cpu := readyState (opened c.cpu)

theorem entered : Initialized (opened c.cpu) c.loopStart :=
  initialized_effect _ c.opened_state.live c.copies_separated

theorem exact_entry : Crypto.ChaCha20.X86_64.execute enter c.cpu = c.loopStart := enter_exec c.cpu

theorem loop_start_pc : c.loopStart.rip = base + 103#64 := by
  rw [c.entered.pc, c.opened_state.pc, c.pc, BitVec.add_assoc]
  rfl

theorem ready_area : workArea c.loopStart = workArea (opened c.cpu) := by
  rw [workArea, workArea, c.entered.retained .rsp (by decide) (by decide)]

theorem ready_input : inputSlot c.loopStart = inputSlot (opened c.cpu) := by
  rw [inputSlot, inputSlot, c.ready_area]

theorem ready_result : resultSlot c.loopStart = resultSlot (opened c.cpu) := by
  rw [resultSlot, resultSlot, c.ready_area]

theorem ready_table : constantTable c.loopStart = constantTable (opened c.cpu) := by
  rw [constantTable, constantTable, c.entered.retained .r12 (by decide) (by decide)]

theorem ready_exponent : publicExponent c.loopStart = publicExponent (opened c.cpu) := by
  rw [publicExponent, publicExponent, c.entered.retained .rbp (by decide) (by decide)]

theorem ready_layout : RoundLayout c.loopStart := by
  constructor
  · rw [c.ready_area]; exact c.opened_layout.area
  · rw [c.ready_exponent]; exact c.opened_layout.exponent
  · rw [c.ready_table]; exact c.opened_layout.table
  · rw [c.ready_area, c.ready_exponent]; exact c.opened_layout.separateExponent
  · rw [c.ready_area, c.ready_table]; exact c.opened_layout.separateTable

theorem ready_access : RoundAccess c.authority c.loopStart :=
  c.opened_access.transport c.ready_area c.ready_table c.ready_exponent

end Invocation

end Crypto.Secp256k1.ModPow.X86_64
