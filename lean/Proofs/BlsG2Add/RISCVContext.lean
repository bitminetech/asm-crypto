import Proofs.BlsG2Add.RISCVStageWindows
import Proofs.BlsG2Add.RISCVEntry
import Proofs.BlsFp2Mul.ScalarMemory
import Proofs.AES128CTR.RISCV64OperandGrants

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (read_field_agree fieldRegion)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

abbrev Path.keeps_grant := @Path.permission

private theorem replay_frame {bytes : List (Array UInt8)} {base : Addr} {s t : CPU}
    {events : List (List Access)} {scope : BorrowScope} (segment : Replay bytes base s events t)
    (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction segment with
  | nil => exact ⟨authority,fun _ _ => rfl⟩
  | @step s _ op _ _ allowed _ ih =>
    obtain ⟨kept, frame⟩ := ih (authority.preserved (op.permissions s))
    refine ⟨kept, fun p outside => (frame p outside).trans ?_⟩
    apply op.protected_cell s p allowed
    cases h : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · exact False.elim (outside (authority.write p h))

theorem Path.frame {start s t : CPU} {events : List (List Access)} {scope : BorrowScope}
    (walk : Path start s events t) (authority : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem ∧ ∀ p, ¬scope.exclusive p → t.mem.cells p = s.mem.cells p := by
  induction walk with
  | nil => exact ⟨authority,fun _ _ => rfl⟩
  | segment _ head _ ih =>
    obtain ⟨mid, before⟩ := replay_frame head authority
    obtain ⟨after, last⟩ := ih mid
    exact ⟨after,fun p outside => (last p outside).trans (before p outside)⟩

structure Pool (start s : CPU) : Prop where
  words : BlsFpNeg.ARM64.readWords s.mem (poolRegion start).base = BlsFpNeg.modulusWords
  arithmetic : ∀ op, BlsFpNeg.ARM64.readWords s.mem (arithmeticPool start op).base = BlsFpNeg.modulusWords
  inverse : s.mem.read64 ((poolRegion start).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem pool_kept {base : Addr} (c : Invocation base) {s t : CPU} {events : List (List Access)}
    (walk : Path c.cpu s events t) (permission : ScopedPermissions (scopeAt c.cpu) s.mem)
    (current : Pool c.cpu s) : Pool c.cpu t := by
  have saved := (walk.frame permission).2
  have cells (p : Addr) (here : (poolRegion c.cpu).Contains p) : t.mem.cells p = s.mem.cells p := by
    apply saved
    intro written
    rcases written with dst | stack
    · exact c.outPool p ⟨dst,here⟩
    · exact c.stackPool p ⟨stack,here⟩
  constructor
  · rw [← current.words]
    have valid : (fieldRegion (poolRegion c.cpu).base).Valid := by
      have h := c.poolValid
      change (poolRegion c.cpu).base.toNat+56 ≤ 2^64 at h
      change (poolRegion c.cpu).base.toNat+48 ≤ 2^64
      omega
    apply read_field_agree _ valid
    intro p inside
    apply cells
    change (poolRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion c.cpu).base.toNat+48 at inside
    exact ⟨inside.1,by change p.toNat < (poolRegion c.cpu).base.toNat+56; omega⟩
  · intro op
    rw [← current.arithmetic op]
    have width : 48 ≤ (arithmeticPool c.cpu op).bytes := by
      cases op
      · change 48 ≤ 48; decide
      · change 48 ≤ 48; decide
      · change 48 ≤ 56; decide
    have valid := c.arithmeticValid op
    apply read_field_agree _ (by
      change (arithmeticPool c.cpu op).base.toNat + 48 ≤ 2^64
      exact Nat.le_trans (Nat.add_le_add_left width _) valid)
    intro p inside
    apply saved
    have h : (arithmeticPool c.cpu op).Contains p := ⟨inside.1, by
      have hit : p.toNat < (arithmeticPool c.cpu op).base.toNat + 48 := inside.2
      change p.toNat < (arithmeticPool c.cpu op).base.toNat + (arithmeticPool c.cpu op).bytes
      omega⟩
    exact fun exclusive => exclusive.elim (fun out => c.outArithmetic op p ⟨out, h⟩)
      (fun stack => c.stackArithmetic op p ⟨stack, h⟩)
  · rw [← current.inverse]
    apply read64_eq_of_cells
    intro (i : Fin 8)
    apply cells
    rw [show 48#64 = BitVec.ofNat 64 48 by rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change (48 : Nat) + i.val < 56; have := i.isLt; omega)

structure AtWrapper (initial s : CPU) (off : Nat) : Prop where
  pc : s.pc = initial.pc + BitVec.ofNat 64 off
  first : s.reg 9 = (layout initial).first
  second : s.reg 18 = (layout initial).second
  output : s.reg 19 = (layout initial).destination
  stack : s.reg 2 = (layout initial).work
  placed : Placed initial s
  windows : Windows (layout initial) (poolRegion initial) s.mem
  scope : ScopedPermissions (scopeAt initial) s.mem
  pool : Pool initial s
  grants : ∀ a : Access, a.permitted initial.mem = true → a.permitted s.mem = true

def transfer (stage : Stage) (off : Nat) : List Crypto.AES128CTR.RISCV64.Op :=
  (arguments stage ++ [call stage off]).map .core

theorem transfer_empty (stage : Stage) (off : Nat) :
    (transfer stage off).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand = [] := by
  have noAddress (r : Crypto.RISCV64.Reg) (o : Operand) :
      (Crypto.AES128CTR.RISCV64.Op.core (address r o)).memoryOperand = none := by
    cases o <;>
      simp only [address] <;> split <;> rfl
  by_cases unary : stage.callee = .square <;>
    simp only [transfer, arguments, unary, if_true, if_false, List.append_nil, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil, noAddress]
  all_goals rfl

end Crypto.BlsG2Add.RISCV64
