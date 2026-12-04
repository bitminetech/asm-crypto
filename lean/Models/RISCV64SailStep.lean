import Models.RISCV64SailMemoryInstructions
import Models.RISCV64SailRegistersStep

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

structure StateAgrees (m : Machine) (s : CPU) : Prop where
  regs : RegistersAgree m s
  ram : RAMAgrees s.mem m

theorem RAMAgrees.of_mem_eq {before after : Machine} {mem : Memory}
    (h : RAMAgrees mem before) (same : after.mem = before.mem) : RAMAgrees mem after := by
  intro a mapped
  rw [same]
  exact h a mapped

theorem RegistersAgree.of_regs_eq {before after : Machine} {s : CPU}
    (h : RegistersAgree before s) (same : after.regs = before.regs) : RegistersAgree after s := by
  refine ⟨same ▸ h.pc, ?_⟩
  intro r
  simpa only [readGpr, same] using h.gprs r

/-- Single-instruction correspondence including the local read/write
permissions, byte-memory contents, PC, integer registers and stable CSRs. -/
def RetiresTo (m : Machine) (bytes : Nat) (i : instruction) (expected : CPU) : Prop :=
  ∃ after, (retireScalar bytes i).run m = .ok true after ∧
    StateAgrees after expected ∧ SystemRegistersAgree m after

abbrev RetiresAs (m : Machine) (s : CPU) (i : instruction) (op : Instruction) :=
  RetiresTo m op.bytes i (op.step s)

theorem load_retiresAs (m : Machine) (s : CPU) (view : StateAgrees m s)
    (bytes : Nat) (dst base : Reg) (imm : BitVec 12) (w : Width) :
    let next := setNextPC m (s.advance bytes).pc
    let a := s.reg base + imm.signExtend 64
    BareMachine next → ScalarDataRAM next a w.bytes → PhysicalRAM next a w.bytes (.Load .Data) →
    (within_mmio_readable (.Physaddr a) w.bytes).run next = .ok false next →
    s.mem.canRead a w.bytes = true →
    RetiresAs m s (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, w == .byte, (w.bytes : Int))))
      ⟨.load w dst base (imm.signExtend 64), bytes⟩ := by
  intro next a bare geometry physical ordinary allowed
  have ram := view.ram.of_mem_eq (after := next) rfl
  have effect := execute_LOAD_RAM next s base dst imm w bare (view.regs.next _) ram
    geometry physical ordinary allowed
  let ins : instruction := .Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, w == .byte, (w.bytes : Int)))
  have run : (executeSupported ins).run next =
      .ok (.Retire_Success ()) (writeGpr next dst (w.load s.mem a)) := by
    cases w <;> exact effect
  obtain ⟨out, retired, registers, same, system⟩ :=
    retireGpr m s view.regs bytes ins dst (w.load s.mem a) run
  exact ⟨out, retired, ⟨registers, view.ram.of_mem_eq same⟩, system⟩

theorem store_retiresAs (m : Machine) (s : CPU) (view : StateAgrees m s)
    (bytes : Nat) (src base : Reg) (imm : BitVec 12) (w : Width) :
    let next := setNextPC m (s.advance bytes).pc
    let a := s.reg base + imm.signExtend 64
    BareMachine next → ScalarDataRAM next a w.bytes → PhysicalRAM next a w.bytes (.Store .Data) →
    (within_mmio_writable (.Physaddr a) w.bytes).run next = .ok false next →
    RetiresAs m s (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, (w.bytes : Int))))
      ⟨.store w src base (imm.signExtend 64), bytes⟩ := by
  intro next a bare geometry physical ordinary
  have ram := view.ram.of_mem_eq (after := next) rfl
  obtain ⟨out, effect, same, memory⟩ := execute_STORE_RAM next s base src imm w bare
    (view.regs.next _) ram geometry physical ordinary
  let ins : instruction := .Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, (w.bytes : Int)))
  have run : (executeSupported ins).run next = .ok (.Retire_Success ()) out := by
    cases w <;> exact effect
  have target : out.regs.get? .nextPC = some (s.advance bytes).pc := by
    rw [same]
    exact lookup_setNextPC _ _
  let pc := (s.advance bytes).pc
  have regs := (view.regs.next pc).of_regs_eq same
  have system : SystemRegistersAgree next out := fun r _ => by rw [same]
  refine ⟨setPC out pc, run_retireScalar m out s view.regs bytes ins pc run target, ?_, ?_⟩
  · have finalRegs := regs.setPC pc
    exact ⟨⟨finalRegs.pc, finalRegs.gprs⟩, memory.of_mem_eq (after := setPC out pc) rfl⟩
  · exact ((SystemRegistersAgree.setNextPC m pc).trans system).trans
      (SystemRegistersAgree.setPC out pc)

end Crypto.RISCV64.SailPort
