import Proofs.AES128CTR.RISCV64MixControl

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

def RVRowRegister (r : Reg) : Prop := keptShiftRegister r ∧ keptRotateRegister r

def mixRowShift (s : CPU) : CPU := runDecoded shiftRowsCode s
def mixRowSelect (s : CPU) : CPU := (mixColumnGate 0x3a#64).step (mixRowShift s)
def mixRowStage (s : CPU) : CPU :=
  let ready := mixRowSelect s
  if s.reg 12#5 = 0#64 then ready else runDecoded (mixRowStore true) (rotateColumns ready)
def runMixRow (s : CPU) : CPU := runDecoded (mixRowStore false) (mixRowStage s)
def runMixRowCycle (s : CPU) : CPU := runDecoded mixRowLatch (runMixRow s)

def mixRowPlane (s : CPU) : BitVec 64 := shiftRowsPlane (s.mem.read64 (mixPlaneAddress s))
def mixRowDifference (s : CPU) : BitVec 64 := mixRowPlane s ^^^ rotateOne (mixRowPlane s)
def mixRowPartial (s : CPU) : BitVec 64 := rotateOne (mixRowPlane s) ^^^ rotateTwo (mixRowDifference s)

def mixRowMemory (s : CPU) : Crypto.RISCV64.Memory :=
  let last := s.reg 12#5 = 0#64
  let scratch := if last then s.mem else s.mem.write64 (mixStoreAddress s true) (mixRowPartial s)
  scratch.write64 (mixPlaneAddress s) (if last then mixRowPlane s else mixRowDifference s)

attribute [local irreducible] runDecoded

set_option maxHeartbeats 1200000 in
theorem row_select_effect (s : CPU) (masks : MixMasks s) :
    let out := mixRowSelect s
    out.reg 7#5 = mixRowPlane s ∧ MixRowRegisters s out ∧
    out.pc = s.pc + (if s.reg 12#5 = 0#64 then 0x8e#64 else 0x56#64) := by
  let rows := mixRowShift s
  obtain ⟨value, frame, cursor⟩ := shift_rows_effect s masks
  have control : rows.reg 12#5 = s.reg 12#5 := frame.regs _ (by unfold keptShiftRegister; decide)
  have selected : mixRowSelect s = { rows with pc := rows.pc +
      (if rows.reg 12#5 = 0#64 then 0x3a#64 else 2#64) } := by
    unfold mixRowSelect
    exact mix_column_gate_effect rows 0x3a#64
  dsimp only
  rw [selected]
  have regs (r : Reg) (keep : keptShiftRegister r) : ({rows with
      pc := rows.pc + if rows.reg 12#5 = 0#64 then 0x3a#64 else 2#64} : CPU).reg r = s.reg r := frame.regs r keep
  refine ⟨value, ⟨regs, frame.mem⟩, ?_⟩
  change rows.pc + (if rows.reg 12#5 = 0#64 then 0x3a#64 else 2#64) = _
  rw [show rows.pc = _ from cursor, control]
  by_cases last : s.reg 12#5 = 0#64 <;> simp [last, BitVec.add_assoc]

private theorem selected_masks (s ready : CPU) (frame : MixRowRegisters s ready) (masks : MixMasks s) : MixMasks ready := by
  refine ⟨fun i => (frame.regs _ ?_).trans (masks.values i)⟩
  unfold keptShiftRegister
  fin_cases i <;> decide +kernel

private theorem keptStoreAddress (r : Reg) (apart : RVRowRegister r) (scratch : Bool) :
    r ≠ (if scratch then 29#5 else 28#5) := by
  cases scratch
  · exact apart.2.2.1
  · exact apart.2.2.2.1

set_option maxRecDepth 8192 in
theorem mix_row_effect (s : CPU) (masks : MixMasks s) :
    let out := runMixRow s
    out.mem = mixRowMemory s ∧ (∀ r, RVRowRegister r → out.reg r = s.reg r) ∧
    out.pc = s.pc + 0x96#64 := by
  let gate := mixRowSelect s
  obtain ⟨value, gateFrame, gatePC⟩ := row_select_effect s masks
  have setup : let out := mixRowStage s
      out.mem = (if s.reg 12#5 = 0#64 then s.mem else s.mem.write64 (mixStoreAddress s true) (mixRowPartial s)) ∧
      out.reg 7#5 = (if s.reg 12#5 = 0#64 then mixRowPlane s else mixRowDifference s) ∧
      (∀ r, RVRowRegister r → out.reg r = s.reg r) ∧ out.pc = s.pc + 0x8e#64 := by
    dsimp only
    unfold mixRowStage
    by_cases last : s.reg 12#5 = 0#64
    · simp only [if_pos last]
      exact ⟨gateFrame.mem, value, fun r keep => gateFrame.regs r keep.1, by simpa only [if_pos last] using gatePC⟩
    · simp only [if_neg last]
      let rotation := rotateColumns gate
      obtain ⟨difference, partialValue, frame, cursor⟩ := rotate_columns_effect gate (selected_masks _ _ gateFrame masks)
      have keep (r : Reg) (apart : RVRowRegister r) : rotation.reg r = s.reg r :=
        (frame.regs r apart.2).trans (gateFrame.regs r apart.1)
      have addr : mixStoreAddress rotation true = mixStoreAddress s true := by
        change rotation.reg 2#5 + rotation.reg 5#5 = s.reg 2#5 + s.reg 5#5
        rw [keep 2#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide),
          keep 5#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide)]
      obtain ⟨mem, registers, pc⟩ := mix_row_store_effect rotation true
      refine ⟨?_, ?_, fun r apart => (registers r (keptStoreAddress r apart true)).trans (keep r apart), ?_⟩
      · rw [mem, addr, frame.mem, gateFrame.mem, show mixStoreValue rotation true = rotation.reg 28#5 from rfl,
          partialValue, value]
        rfl
      · change (runDecoded (mixRowStore true) rotation).reg 7#5 = _
        rw [registers 7#5 (by decide), difference, value]
        rfl
      · rw [pc, cursor, gatePC, if_neg last, BitVec.add_assoc, BitVec.add_assoc]
        rfl
  let staged := mixRowStage s
  obtain ⟨scratch, plane, stable, start⟩ := setup
  obtain ⟨mem, registers, pc⟩ := mix_row_store_effect staged false
  have addr : mixStoreAddress staged false = mixPlaneAddress s := by
    change staged.reg 10#5 + staged.reg 5#5 = s.reg 10#5 + s.reg 5#5
    rw [stable 10#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide),
      stable 5#5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide)]
  unfold runMixRow
  refine ⟨?_, fun r keep => (registers r (keptStoreAddress r keep false)).trans (stable r keep), ?_⟩
  · rw [mem, mixRowMemory, addr, scratch, show mixStoreValue staged false = staged.reg 7#5 from rfl, plane]
  · rw [pc, start, BitVec.add_assoc]
    rfl

theorem mix_row_cycle_effect (s : CPU) (i : Fin 8) (masks : MixMasks s)
    (index : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val)) :
    let out := runMixRowCycle s
    out.mem = mixRowMemory s ∧ out.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1)) ∧
    (∀ r, RVRowRegister r → r ≠ 5#5 → out.reg r = s.reg r) ∧
    out.pc = s.pc + (if i.val + 1 < 8 then 0#64 else 0xa0#64) := by
  let plane := runMixRow s
  obtain ⟨memory, regs, cursor⟩ := mix_row_effect s masks
  have count : plane.reg 5#5 = BitVec.ofNat 64 (8 * i.val) :=
    (regs 5 (by unfold RVRowRegister keptShiftRegister keptRotateRegister; decide)).trans index
  obtain ⟨next, mem, kept, pc⟩ := mix_row_latch_effect plane i count
  refine ⟨mem.trans memory, next, fun r outside index => (kept r index outside.2.2.1).trans (regs r outside), ?_⟩
  unfold runMixRowCycle
  rw [pc, cursor, BitVec.add_assoc]
  by_cases more : i.val + 1 < 8
  · rw [if_pos more, if_pos more, show 0x96#64 + (-0x96#64) = 0#64 from rfl]
  · rw [if_neg more, if_neg more]
    rfl

end Crypto.AES128CTR.RISCV64
