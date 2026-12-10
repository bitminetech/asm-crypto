import Proofs.BlsG1Add.RISCVStandardDispatch
import Proofs.AES128CTR.RISCV64OperandGrants

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64 (address inputAddress linkedCall)
open Crypto.BlsG1Double (Operation)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (read_field_agree fieldRegion)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem Path.keeps_grant {start s t : CPU} {events : List (List Access)} (p : Path start s events t)
    (a : Access) (g : a.permitted s.mem = true) : a.permitted t.mem = true := by
  have segment {bytes : List (Array UInt8)} {base : Addr} {before after : CPU} {e : List (List Access)}
      (r : Replay bytes base before e after) (g : a.permitted before.mem = true) :
      a.permitted after.mem = true := by
    induction r with
    | nil => exact g
    | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a g)
  induction p with
  | nil => exact g
  | segment _ head _ ih => exact ih (segment head g)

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

theorem pools_kept {base : Addr} (c : Invocation base) {s t : CPU} {events : List (List Access)}
    (walk : Path c.cpu s events t) (permission : ScopedPermissions (scopeAt c.cpu) s.mem)
    (current : Pools c.cpu s) : Pools c.cpu t := by
  have saved := (walk.frame permission).2
  have cells (op : Operation) (p : Addr) (here : (poolRegion c.cpu op).Contains p) : t.mem.cells p = s.mem.cells p := by
    apply saved
    intro written
    rcases written with dst | stack
    · exact c.outPool op p ⟨dst,here⟩
    · exact c.stackPool op p ⟨stack,here⟩
  constructor
  · intro op
    rw [← current.words op]
    have valid : (fieldRegion (poolRegion c.cpu op).base).Valid := by
      have h := c.poolValid op
      cases op <;> simp only [poolRegion, Crypto.Baseline.Region.Valid, fieldRegion] at h ⊢ <;> omega
    apply read_field_agree _ valid
    intro p inside
    apply cells op
    change (poolRegion c.cpu op).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion c.cpu op).base.toNat+48 at inside
    cases op <;> change _ ≤ p.toNat ∧ p.toNat < _ <;> simp only [poolRegion] at inside ⊢ <;> omega
  · rw [← current.inverse]
    apply read64_eq_of_cells
    intro (i : Fin 8)
    apply cells .mul
    rw [show 48#64 = BitVec.ofNat 64 48 by rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.poolValid .mul) _ (by change (48 : Nat) + i.val < 56; have := i.isLt; omega)

structure AtWrapper (initial s : CPU) (off : Nat) : Prop where
  pc : s.pc = initial.pc + BitVec.ofNat 64 off
  first : s.reg 9 = (layout initial).first
  second : s.reg 18 = (layout initial).second
  output : s.reg 19 = (layout initial).destination
  stack : s.reg 2 = (layout initial).work
  placed : Placed initial s
  windows : ∀ op, Windows (layout initial) (poolRegion initial op) s.mem
  scope : ScopedPermissions (scopeAt initial) s.mem
  pool : Pools initial s

def transfer (stage : Stage) (off : Nat) : List Crypto.AES128CTR.RISCV64.Op :=
  (arguments stage ++ [linkedCall (delta stage.operation) off]).map .core

private theorem transfer_empty (stage : Stage) (off : Nat) :
    (transfer stage off).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand = [] := by
  have noAddress (r : Crypto.RISCV64.Reg) (o : Operand) :
      (Crypto.AES128CTR.RISCV64.Op.core (address r o)).memoryOperand = none := by
    cases o <;>
      simp only [address, inputAddress] <;> split <;> rfl
  simp only [transfer, arguments, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.filterMap_cons, List.filterMap_nil, noAddress, List.nil_append]
  rfl

def dispatchOutput (stage : Stage) (offset : Nat) (s : CPU) :=
  runDecoded (leafCode stage.operation) (entered stage offset s)

def siteEvents (stage : Stage) (offset : Nat) (s : CPU) : List (List Access) :=
  observations (transfer stage offset) s ++ observations (leafCode stage.operation) (entered stage offset s)

theorem stage_run {base : Addr} (c : Invocation base) (stage : Stage) {s : CPU} {off offset : Nat}
    (atStart : AtWrapper c.cpu s off) (atSite : off + argumentBytes stage = offset)
    (code : checkFragment Crypto.BlsG1Add.StandardImage.riscvInstructions off (transfer stage offset) = true)
    (returnAligned : (c.cpu.pc+BitVec.ofNat 64 (offset+4)).toNat % 2 = 0)
    (separatedLeft : stage.left ≠ .temporary stage.output)
    (separatedRight : stage.right ≠ .temporary stage.output)
    (left : operandValue (layout c.cpu) s.mem stage.left < modulus)
    (right : operandValue (layout c.cpu) s.mem stage.right < modulus) :
    let t := dispatchOutput stage offset s
    Path c.cpu s (siteEvents stage offset s) t ∧ AtWrapper c.cpu t (offset+4) ∧
      StageEffect (layout c.cpu) stage s.mem t.mem := by
  let entry := entered stage offset s
  let out := dispatchOutput stage offset s
  have p := argument_effect stage s
  have px : (prepared stage s).pc = c.cpu.pc + BitVec.ofNat 64 offset := by
    rw [p.pc,atStart.pc,BitVec.add_assoc,← BitVec.ofNat_add,atSite]
  obtain ⟨enteredPC, enteredLink, entryMem⟩ := call_effect c.cpu.pc stage offset s px
  have imageAddr : (imageFor stage.operation).addr c.cpu = c.cpu.pc +
      BitVec.ofInt 64 (delta stage.operation) := by cases stage.operation <;> rfl
  have prelude : runDecoded (transfer stage offset) s = entry := by
    unfold transfer
    rw [run_core, Crypto.Poly1305.RISCV64.execute_append]
    rfl
  have headPath := Path.one atStart.placed Image.wrapper code atStart.pc (DataGrants.no_memory _ _ (transfer_empty stage offset))
  rw [prelude] at headPath
  have enteredReg (reg : Crypto.RISCV64.Reg) (stable : reg ≠ 1#5) : entry.reg reg = (prepared stage s).reg reg := by
    change ((prepared stage s).put 1 ((prepared stage s).pc+4#64)).reg reg = _
    have neq : reg ≠ (1 : Crypto.RISCV64.Reg) := stable
    simp only [Crypto.RISCV64.reg_put, if_neg neq]
    split
    · rename_i zero
      rw [zero,Crypto.RISCV64.reg_zero]
    · rfl
  have opAddr (operand : Operand) :
      operandAddress s operand = (operand.region (layout c.cpu)).base := by
    cases operand with
    | first i => rw [operandAddress,atStart.first]; rfl
    | second i => rw [operandAddress,atStart.second]; rfl
    | temporary i => rw [operandAddress,atStart.stack]; rfl
  have actual : AtLeaf c.cpu stage entry := ⟨enteredPC.trans imageAddr.symm,
    (enteredReg 12 (by decide)).trans (p.output.trans (opAddr _)),
    (enteredReg 10 (by decide)).trans (p.left.trans (opAddr _)),
    (enteredReg 11 (by decide)).trans (p.right.trans (opAddr _)),
    (enteredReg 2 (by decide)).trans (p.workspace.trans atStart.stack)⟩
  have windows : Windows (layout c.cpu) (poolRegion c.cpu stage.operation) entry.mem := by rw [entryMem]; exact atStart.windows stage.operation
  have pool : Pools c.cpu entry := by
    exact ⟨by intro op; rw [entryMem]; exact atStart.pool.words op,by rw [entryMem]; exact atStart.pool.inverse⟩
  obtain ⟨body,written,first,second,dst,sp,back,zero⟩ := child_pipeline c actual (headPath.keeps_placed atStart.placed)
    windows pool separatedLeft separatedRight (by rwa [entryMem]) (by rwa [entryMem])
  have walk := headPath.append body
  have ret : out.pc = c.cpu.pc + BitVec.ofNat 64 (offset+4) := by
    rw [show out.pc = entry.reg 1 &&& 18446744073709551614#64 from back, enteredLink]
    apply Crypto.HMACSHA256.RISCV64.aligned_link
    exact returnAligned
  have frame := walk.frame atStart.scope
  have effect : StageEffect (layout c.cpu) stage s.mem out.mem := by
    rw [← entryMem]
    exact written
  exact ⟨walk,⟨ret,first.trans ((enteredReg 9 (by decide)).trans (p.firstPointer.trans atStart.first)),
    second.trans ((enteredReg 18 (by decide)).trans (p.secondPointer.trans atStart.second)),
    dst.trans ((enteredReg 19 (by decide)).trans (p.outPointer.trans atStart.output)),sp.trans actual.stack,
    walk.keeps_placed atStart.placed,fun op => (atStart.windows op).transport (fun a h => walk.keeps_grant a h),frame.1,
    pools_kept c walk atStart.scope atStart.pool⟩,effect⟩

end Crypto.BlsG1Add.Standard.RISCV64
