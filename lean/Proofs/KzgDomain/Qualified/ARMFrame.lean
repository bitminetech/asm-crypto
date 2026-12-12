import Proofs.KzgDomain.Qualified.ARMCode
import Proofs.ARM64.LinkedExecution
import Proofs.HMACSHA256.ARM64Scheduling
import Proofs.ARM64.ImportedMemoryLocality

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.ARM64

open Arm64

open Crypto.Baseline (AccessEvent BorrowScope CallAccess)
open Crypto.ARM64.Imported (InstructionObservation BorrowEnvironment instructionObservation observedAccessEvent
  dataAccesses cells_write8_outside)
open Crypto.ARM64.Linked (LinkedSchedule Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_cases extraScalar local_permissions)
open Crypto.HMACSHA256.ARM64 (local_readable)

private theorem sized_store_keeps (m : Memory) (size : MemWidth) (address value p : Word)
    (away : ∀ i : Nat, i < size.bytes → p ≠ address + BitVec.ofNat 64 i) :
    (m.writeSized size address value).cells p = m.cells p := by
  cases size
  case B8 =>
    have h0 := away 0 (by decide)
    simpa [Memory.writeSized] using cells_write8_outside m address p (value.truncate 8) (by simpa using h0)
  all_goals
    have h0 : p ≠ address := by simpa using away 0 (by decide)
    have h1 : p ≠ address + 1#64 := away 1 (by decide)
  case H16 => simp [Memory.writeSized, Memory.write16, h0, h1]
  all_goals
    have h2 : p ≠ address + 2#64 := away 2 (by decide)
    have h3 : p ≠ address + 3#64 := away 3 (by decide)
  case W32 => simp [Memory.writeSized, Memory.write32, h0, h1, h2, h3]
  case X64 =>
    have h4 : p ≠ address + 4#64 := away 4 (by decide)
    have h5 : p ≠ address + 5#64 := away 5 (by decide)
    have h6 : p ≠ address + 6#64 := away 6 (by decide)
    have h7 : p ≠ address + 7#64 := away 7 (by decide)
    simp [Memory.writeSized, Memory.write64, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem local_keeps {instruction : Instr} (s : State) (p : Word)
    (admitted : Crypto.Poly1305.ARM64.localInstruction instruction = true)
    (outside : ¬(observedAccessEvent (instructionObservation instruction s)).writes p) : (execute instruction s).mem.cells p = s.mem.cells p := by
  rcases local_cases admitted with ordinary | extra
  · cases instruction <;> simp only [Crypto.ARM64.Imported.permittedInstruction, Bool.false_eq_true] at ordinary
    case str size reg address =>
      simp only [execute, execInstWithSvc, execStr]
      split
      · rfl
      · rename_i aligned
        split
        · rfl
        · have away : ∀ i : Nat, i < size.bytes → p ≠ (evalAddrMode s address).1 + BitVec.ofNat 64 i :=
            fun i h equal => outside ⟨⟨true, _, size.bytes⟩, by simp [instructionObservation, dataAccesses],
              rfl, i, h, equal⟩
          split <;> exact sized_store_keeps _ _ _ _ p away
    case stp width r1 r2 address =>
      cases width <;> simp only [execute, execInstWithSvc, execStp]
      all_goals
        split
        · rfl
        · split
          · rfl
          · split <;>
              simp only [State.advancePC, State.writeReg64, State.setMem] <;>
              refine ((sized_store_keeps _ _ _ _ p ?_).trans (sized_store_keeps _ _ _ _ p ?_)) <;>
              intro i h equal <;>
              exact outside ⟨⟨true, _, _⟩, by simp [instructionObservation, dataAccesses], rfl, i, h, equal⟩
    all_goals
      simp only [execute, execInstWithSvc, execLdr, execLdp, execAddSubImm, execLogicalImm, execMoveWide,
        execBitfield, execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1]
      repeat' split
      all_goals rfl
  · cases instruction <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals
      simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
      repeat' split
      all_goals rfl

theorem operation_frame {op : Instr} (admitted : Operation op) (s : State) (p : Word)
    (outside : ¬(observedAccessEvent (instructionObservation op s)).writes p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases admitted with
  | call => rfl
  | pure effect => rw [effect.keepsMemory]
  | localStep valid => exact local_keeps s p valid outside

theorem schedule_frame {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s out : State} {obs : List InstructionObservation}
    (run : LinkedSchedule programs env tick s obs out) (p : Word) (held : borrow.protected p)
    (outside : ∀ e ∈ obs, ¬(observedAccessEvent e).writes p) : out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s _ op _ rest allowed _ _ _ _ _ tail ih =>
    exact (ih (fun e hit => outside e (List.mem_cons_of_mem _ hit))).trans
      ((operation_frame allowed (env.advance tick s) p (outside _ List.mem_cons_self)).trans
        (env.cells tick s trivial p held).symm)

theorem schedule_permissions {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s out : State} {obs : List InstructionObservation}
    (run : LinkedSchedule programs env tick s obs out) (p : Word) (held : borrow.protected p) :
    out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step tick s _ op _ rest allowed _ _ _ _ _ tail ih =>
    have operation : (execute op (env.advance tick s)).mem.perm p = (env.advance tick s).mem.perm p := by
      cases allowed with
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
      | localStep valid => exact local_permissions op valid _ p
    exact ih.trans (operation.trans (by simp only [Memory.perm, env.cells tick s trivial p held]))

private theorem read_byte_of_cell {m n : Memory} {p : Word} (same : m.cells p = n.cells p) :
    m.canRead p 1 = n.canRead p 1 := by
  apply Crypto.ARM64.Imported.canRead_cells_eq
  intro i fit
  have zero : i = 0 := by omega
  simpa [zero] using same

theorem schedule_writable {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s out : State} {obs : List InstructionObservation}
    (run : LinkedSchedule programs env tick s obs out) (p : Word) (held : borrow.protected p) :
    out.mem.canWrite p 1 = s.mem.canWrite p 1 := by
  simp only [Memory.canWrite, Memory.allPerm, schedule_permissions run p held]

theorem schedule_readable {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s out : State} {obs : List InstructionObservation}
    (run : LinkedSchedule programs env tick s obs out) (p : Word) (held : borrow.protected p)
    (canRead : s.mem.canRead p 1 = true) : out.mem.canRead p 1 = true := by
  induction run with
  | nil => exact canRead
  | @step tick s _ op _ rest allowed _ _ _ _ _ tail ih =>
    have readable : (env.advance tick s).mem.canRead p 1 = true :=
      (read_byte_of_cell (env.cells tick s trivial p held)).symm.trans canRead
    apply ih
    cases allowed with
    | call => exact readable
    | pure effects => rw [effects.keepsMemory]; exact readable
    | localStep valid =>
      rcases local_cases valid with ordinary | extra
      · exact local_readable _ _ p 1 ordinary readable
      · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
        all_goals
          simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
          repeat' split
          all_goals exact readable

theorem schedule_append {Image : Type} {programs : Image → Program} {borrow : BorrowScope}
    {env : BorrowEnvironment borrow (fun _ => True)} {tick : Nat} {s m out : State}
    {one two : List InstructionObservation} (first : LinkedSchedule programs env tick s one m)
    (second : LinkedSchedule programs env (tick + one.length) m two out) :
    LinkedSchedule programs env tick s (one ++ two) out := by
  induction first with
  | nil => simpa using second
  | step op running site fetched global safe rest ih =>
    exact .step op running site fetched global safe
      (ih (by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using second))

end Crypto.Kzg.Domain.Qualified.ARM64
