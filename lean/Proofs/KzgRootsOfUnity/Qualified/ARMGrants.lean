import Proofs.KzgRootsOfUnity.Qualified.ARMLinked
import Proofs.HMACSHA256.ARM64Ranges

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff cells_write8_outside canWrite_writeSized)
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (local_readable)
open Crypto.Poly1305.ARM64 (local_cases extraScalar)

private theorem keeps_readable {instruction : Instr} (admitted : Operation instruction)
    (s : State) (p : Word) (n : Nat) (readable : s.mem.canRead p n = true) :
    (execute instruction s).mem.canRead p n = true := by
  cases admitted with
  | call => exact readable
  | pure effects => rw [effects.keepsMemory]; exact readable
  | localStep valid =>
    rcases local_cases valid with ordinary | extra
    · exact local_readable _ s p n ordinary readable
    · cases instruction <;> simp only [extraScalar, Bool.false_eq_true] at extra
      all_goals
        simp only [execute, execInstWithSvc, execAddSubCarry, execDataProc3, execCondSelect]
        repeat' split
        all_goals exact readable

theorem readable_after {base : Word} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Word) (n : Nat)
    (readable : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact readable
  | step admitted _ _ _ _ ih => exact ih (keeps_readable admitted _ p n readable)

theorem writable_after {base : Word} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Word) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, path.keeps_permissions, ih]

def writableByte (m : Memory) (p : Word) : Bool := (m.perm p).w && !(m.perm p).x

private theorem sized_store_keeps (m : Memory) (size : MemWidth) (address value p : Word)
    (within : m.canWrite address size.bytes = true) (outside : writableByte m p = false) :
    (m.writeSized size address value).cells p = m.cells p := by
  have away (i : Nat) (fit : i < size.bytes) : p ≠ address + BitVec.ofNat 64 i := by
    intro equal
    have permission := (allPerm_true_iff m (fun q => q.w && !q.x) address size.bytes).mp within i fit
    rw [equal] at outside
    exact Bool.false_ne_true (outside.symm.trans permission)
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

private theorem store_two_keeps (s : State) (sz : MemWidth) (first next : Word) (r1 r2 : Reg) (p : Word)
    (write1 : s.mem.canWrite first sz.bytes = true) (write2 : s.mem.canWrite next sz.bytes = true)
    (outside : writableByte s.mem p = false) :
    ((s.mem.writeSized sz first (s.readReg64 r1)).writeSized sz next (s.readReg64 r2)).cells p =
      s.mem.cells p := by
  let mid := s.mem.writeSized sz first (s.readReg64 r1)
  have firstEquation : mid.cells p = s.mem.cells p := sized_store_keeps _ _ _ _ p write1 outside
  have still : writableByte mid p = false := by
    unfold writableByte Memory.perm at *
    rwa [firstEquation]
  have second : mid.canWrite next sz.bytes = true := by simpa [mid] using write2
  exact (sized_store_keeps mid sz next (s.readReg64 r2) p second still).trans firstEquation

private theorem granted_pair {a b : Bool} (succeeds : ¬(!(a && b)) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem local_keeps {instruction : Instr} (s : State) (p : Word)
    (admitted : Crypto.Poly1305.ARM64.localInstruction instruction = true)
    (outside : writableByte s.mem p = false) : (execute instruction s).mem.cells p = s.mem.cells p := by
  rcases local_cases admitted with ordinary | extra
  · cases instruction <;> simp only [Crypto.ARM64.Imported.permittedInstruction, Bool.false_eq_true] at ordinary
    case str size reg address =>
      simp only [execute, execInstWithSvc, execStr]
      split
      · rfl
      · rename_i aligned
        split
        · rfl
        · rename_i grant
          have writable : s.mem.canWrite (evalAddrMode s address).1 size.bytes = true := by
            simpa using grant
          split <;> exact sized_store_keeps _ _ _ _ p writable outside
    case stp width r1 r2 address =>
      cases width <;> simp only [execute, execInstWithSvc, execStp]
      all_goals
        split
        · rfl
        · split
          · rfl
          · rename_i grants
            obtain ⟨first, second⟩ := granted_pair grants
            split <;> exact store_two_keeps _ _ _ _ _ _ p first second outside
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

theorem fixed_after {base : Word} {s t : State} {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) (p : Word) (outside : writableByte s.mem p = false) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step before out instruction tag events admitted live site fetched rest ih =>
    have preserved : (execute instruction before).mem.cells p = before.mem.cells p := by
      cases admitted with
      | call => rfl
      | pure effect => rw [effect.keepsMemory]
      | localStep valid => exact local_keeps before p valid outside
    have still : writableByte (execute instruction before).mem p = false := by
      unfold writableByte Memory.perm at *
      rwa [preserved]
    exact (ih still).trans preserved

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
