import Proofs.BlsFp12Frobenius.X86DataGrants

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86
open Crypto.X86_64 (DataByte)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (relative)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

private theorem halfword_stable {base : Val} (c : Invocation base) {s : Cpu}
    (stable : TablesStable base c.cpu.mem s.mem) (off : Nat)
    (fits : off + 2 ≤ (Table.region base .positions).bytes) :
    load16 s.mem ((Table.region base .positions).base + BitVec.ofNat 64 off) =
      load16 c.cpu.mem ((Table.region base .positions).base + BitVec.ofNat 64 off) := by
  unfold load16
  apply congrArg₂ BitVec.append
  · apply byte_from_cells
    rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact stable .positions _ (caller_region_contains_offset _ (c.tableValid .positions) _ (by omega))
  · exact byte_from_cells (stable .positions _ (caller_region_contains_offset _ (c.tableValid .positions) _ (by omega)))

theorem TablesStable.index {base : Val} (c : Invocation base) {s : Cpu}
    (stable : TablesStable base c.cpu.mem s.mem) (i : Fin 6) :
    IndexContents base s i := by
  have low := halfword_stable c stable (4*i.val) (by
    change _ ≤ 24
    have := i.isLt
    omega)
  have high := halfword_stable c stable (4*i.val+2) (by
    change _ ≤ 24
    have := i.isLt
    omega)
  have address : (Table.region base .positions).base + BitVec.ofNat 64 (4*i.val+2) = positionAddr base i + 2#64 := by
    simp [positionAddr, Table.region, BitVec.ofNat_add, BitVec.add_assoc]
  rw [address] at high
  exact ⟨low.trans (c.offsets i).offset, high.trans (c.offsets i).degree⟩

private theorem index_scale (i : Fin 6) :
    BitVec.ofNat 64 i.val * 4#64 = BitVec.ofNat 64 (4*i.val) := by fin_cases i <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem address_grants {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6)
    (ready : Pointers base c.cpu s i.val) (pc : s.rip = base + 30#64) (live : s.ms = none) :
    DataGrants c.authority addresses s := by
  let whereTable := {s with regs := s.regs.set .rax (positions base), rip := base + 37#64}
  have tableDelta : 37#64 + BitVec.ofInt 64 (x86PositionsDelta - 37) =
      BitVec.ofInt 64 x86PositionsDelta := by decide +kernel
  have lea : step ⟨.lea .q .rax (relative (BitVec.ofInt 64 (x86PositionsDelta - 37))), 7⟩ s = whereTable := by
    simp [X86.step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, relative, Ea.addr, Ea.offset,
      positions, whereTable, pc, BitVec.add_assoc, tableDelta]
  have addr1 : (indexOperand 0).addr whereTable (whereTable.rip + 5#64) = positionAddr base i := by
    simp (config := {decide := true}) [indexOperand, Ea.addr, Ea.offset, Scale.toVal, whereTable, positionAddr,
      Regs.get_set_same, Regs.get_set_ne, ready.index, index_scale, BitVec.add_comm]
  let readPos := step positionLoad whereTable
  have posStep := position_load_step whereTable live
  have addr2 : (indexOperand 2).addr readPos (readPos.rip + 6#64) = positionAddr base i + 2#64 := by
    rw [show readPos = _ from posStep]
    simp (config := {decide := true}) [indexOperand, Ea.addr, Ea.offset, Scale.toVal, whereTable, positionAddr,
      Regs.get_set_same, Regs.get_set_ne, ready.index, index_scale, BitVec.add_assoc, BitVec.add_comm]
  unfold addresses
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [lea]
  refine ⟨⟨[⟨false, positionAddr base i, 2⟩], ?_, ?_⟩, ?_⟩
  · change some ([⟨false, (indexOperand 0).addr whereTable (whereTable.rip + 5#64), 2⟩] : List DataAccess) = _
    rw [addr1]
  · intro access hit p held
    obtain rfl := List.mem_singleton.mp hit
    exact scoped_read_window c .positions (4*i.val) 2 (by change _ ≤ 24; have := i.isLt; omega) p held
  change DataGrants c.authority (degreeLoad :: _) readPos
  have distinct : degreeLoad ≠ positionLoad := by decide +kernel
  refine ⟨⟨[⟨false, positionAddr base i + 2#64, 2⟩], ?_, ?_⟩, ?_⟩
  · change some ([⟨false, (indexOperand 2).addr readPos (readPos.rip + 6#64), 2⟩] : List DataAccess) = _
    rw [addr2]
  · intro access hit p held
    obtain rfl := List.mem_singleton.mp hit
    have whereAt : (Table.region base .positions).base + BitVec.ofNat 64 (4*i.val+2) =
        positionAddr base i + 2#64 := by
      simp [positionAddr, Table.region, BitVec.ofNat_add, BitVec.add_assoc]
    rw [← whereAt] at held
    exact scoped_read_window c .positions (4*i.val+2) 2 (by change _ ≤ 24; have := i.isLt; omega) p held
  exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩

end Crypto.BlsFp12Frobenius.X86_64
