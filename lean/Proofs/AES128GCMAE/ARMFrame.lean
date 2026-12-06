import Proofs.AES128GCMAE.ARMGeometry
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction extraScalar)

theorem write_width_frame (m : Arm64.Memory) (width : MemWidth) (start value p : Addr)
    (outside : ¬∃ i, i < width.bytes ∧ p = start + BitVec.ofNat 64 i) :
    (m.writeSized width start value).cells p = m.cells p := by
  have delta : width.bytes ≤ (p - start).toNat :=
    Nat.le_of_not_gt (fun h => outside ⟨_, h, (address_reconstruct start p).symm⟩)
  cases width
  · have h : p ≠ start := fun eq => outside ⟨0, by decide, by simpa using eq⟩
    exact cells_write8_outside _ _ _ _ h
  · have h0 : p ≠ start := fun eq => outside ⟨0, by decide, by simpa using eq⟩
    have h1 : p ≠ start + 1#64 := fun eq => outside ⟨1, by decide, eq⟩
    simp only [Memory.writeSized, Memory.write16, BitVec.add_zero, cells_write8_outside _ _ _ _ h0,
      cells_write8_outside _ _ _ _ h1]
  · exact write32_cells_outside _ _ _ _ delta
  · exact write64_cells_outside _ _ _ _ delta

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private theorem local_frame (op : Instr) (allowed : localInstruction op = true) (s : State) (p : Addr)
    (outside : ¬(observedAccessEvent (instructionObservation op s)).writes p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  have byte (a : DataAccess) (member : a ∈ dataAccesses op s) (writing : a.write = true) :
      ¬∃ i, i < a.bytes ∧ p = a.address + BitVec.ofNat 64 i :=
    fun ⟨i, range, addr⟩ => outside ⟨a, member, writing, i, range, addr⟩
  cases op <;> simp only [localInstruction, extraScalar, permittedInstruction, Bool.false_or,
    Bool.false_eq_true] at allowed
  case str width rt addr =>
    have write := byte ⟨true, (evalAddrMode s addr).1, width.bytes⟩ (by simp [dataAccesses]) rfl
    simp only [execute, execInstWithSvc, execStr]
    repeat' split
    all_goals simp only [State.advancePC, State.setMem, State.setStatus, State.writeReg64]
    all_goals first | rfl | exact write_width_frame _ _ _ _ _ write
  case stp width rt1 rt2 addr =>
    have first := byte _ (locality_stp_first_member width rt1 rt2 addr s) rfl
    have second := byte _ (locality_stp_second_member width rt1 rt2 addr s) rfl
    cases width <;> simp only [pairSize, pairStep] at first second
    all_goals simp only [execute, execInstWithSvc, execStp]
    all_goals repeat' split
    all_goals simp only [State.advancePC, State.setMem, State.setStatus, State.writeReg64]
    all_goals first | rfl | exact (write_width_frame _ _ _ _ _ second).trans (write_width_frame _ _ _ _ _ first)
  all_goals simp only [execute, execInstWithSvc, execLdr, execLdp, execAddSubImm, execLogicalImm,
    execMoveWide, execBitfield, execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1,
    execAddSubCarry, execDataProc3, execCondSelect]
  all_goals repeat' split
  all_goals rfl

theorem written_frame {base : Addr} {s out : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) s events out) (p : Addr)
    (outside : ∀ e ∈ events, ¬(observedAccessEvent e).writes p) : out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step before _ op _ _ allowed _ _ _ _ ih =>
    have head := outside _ (List.mem_cons_self ..)
    have frame : (execute op before).mem.cells p = before.mem.cells p := by
      cases allowed with
      | localStep form => exact local_frame op form before p head
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
    exact (ih (fun e member => outside e (List.mem_cons_of_mem _ member))).trans frame

theorem shared_frame {base : Addr} (call : Invocation base) {out : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events out) (p : Addr) (shared : call.scope.shared p) :
    out.mem.cells p = call.cpu.mem.cells p :=
  written_frame run p (fun e found write => call.separate p ((run.borrowed_accesses call.permissions e found).2.1 p write) shared)

end Crypto.AES128GCMAE.ARM64
