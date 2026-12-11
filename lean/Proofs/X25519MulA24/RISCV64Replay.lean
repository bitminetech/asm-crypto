import Proofs.X25519MulA24.RISCV64Serial

namespace Crypto.X25519.MulA24.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute LeafGrants SameLeafAddresses Replay loaded
  leaf_fragment leaf_fragment_public)

open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.Poly1305.RISCV64 (LeafImage decodeAt fetch_loaded)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

def beforeReturn (s : CPU) : CPU := execute body s

private theorem body_pc (s : CPU) : (beforeReturn s).pc = s.pc + 126#64 := by
  simp (config := {decide := true}) [beforeReturn, body, scale, constant, lowProduct, scaleColumn,
    foldTop, foldLast, stores, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

private abbrev statusOp := scalar (.addi 10 0 0) 2
private abbrev retOp := scalar .ret 2

def returnEvents (s : CPU) : List (List Access) :=
  [statusOp.accesses (beforeReturn s), retOp.accesses (statusOp.step (beforeReturn s))]

structure Path {base : Addr} (s : CPU) (events : List (List Access)) : Prop where
  main : Replay instructions base s body events (beforeReturn s)
  tail : Replay instructions base (beforeReturn s) returnCode (returnEvents s) (execute program s)

private theorem replay_append {base : Addr} {s t u : CPU} {a b : List Op} {x y : List (List Access)}
    (front : Replay instructions base s a x t) (back : Replay instructions base t b y u) :
    Replay instructions base s (a ++ b) (x ++ y) u := by
  induction front with
  | nil => exact back
  | step fetched grants _ ih => exact .step fetched grants (ih back)

theorem Path.full {base : Addr} {s : CPU} {es : List (List Access)} (p : Path (base := base) s es) :
    Replay instructions base s program (es ++ returnEvents s) (execute program s) :=
  replay_append p.main p.tail

private theorem code_kept {base : Addr} {s t : CPU} {ops : List Op} {es : List (List Access)}
    (ran : Replay instructions base s ops es t) (initial : loaded instructions base s)
    (grant : s.mem.canExec base (byteLength instructions) = true) :
    loaded instructions base t ∧ t.mem.canExec base (byteLength instructions) = true := by
  induction ran with
  | nil => exact ⟨initial, grant⟩
  | @step s t op _ _ _ allowed _ ih =>
    have nextGrant : (op.step s).mem.canExec base (byteLength instructions) = true := by
      apply (allPerm_true_iff _ _ _ _).mpr
      intro i hi
      rw [op.permissions]
      exact (allPerm_true_iff _ _ _ _).mp grant i hi
    apply ih _ nextGrant
    intro i hi
    have exec := (allPerm_true_iff _ _ _ _).mp grant i hi
    have forbid : ((s.mem.perm (base + BitVec.ofNat 64 i)).w &&
        !(s.mem.perm (base + BitVec.ofNat 64 i)).x) = false := by simp [exec]
    change UInt8.ofBitVec ((op.step s).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [read8_of_cell _ (op.protected_cell s _ allowed forbid)]
    exact initial i hi

private theorem fetchPermission {base : Addr} (s : CPU) (off : Nat)
    (grant : s.mem.canExec base (byteLength instructions) = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (even : base.toNat % 2 = 0)
    (offEven : off % 2 = 0) (inside : off + 2 ≤ byteLength instructions) :
    (Access.fetch s.pc 2).permitted s.mem = true := by
  have exec : s.mem.canExec s.pc 2 = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp grant (off+i) (by omega)
  have aligned : s.pc.toNat % 2 = 0 := by
    rw [pc, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp [Access.permitted, exec, aligned]

set_option maxRecDepth 8192 in
theorem path {base : Addr} {s : CPU} (pc : s.pc = base)
    (image : loaded instructions base s) (grants : LeafGrants leaf base s) :
    ∃ events, Path (base := base) s events := by
  obtain ⟨events, main⟩ := leaf_fragment leaf path_checked (by simpa using pc) image grants
  let mid := beforeReturn s
  obtain ⟨code, exec⟩ := code_kept main image grants.codeExec
  have p0 : mid.pc = base + BitVec.ofNat 64 126 := (body_pc s).trans (congrArg (· + 126#64) pc)
  have p1 : (statusOp.step mid).pc = base + BitVec.ofNat 64 128 := by
    rw [statusOp.linear_pc (by decide), p0]
    rw [BitVec.add_assoc]
    rfl
  have executeStatus : (statusOp.step mid).mem = mid.mem := rfl
  have code1 : loaded instructions base (statusOp.step mid) := by
    simpa only [loaded, executeStatus] using code
  have exec1 : (statusOp.step mid).mem.canExec base (byteLength instructions) = true := by
    rw [executeStatus]
    exact exec
  have fetch0 := fetch_loaded code p0 (by decide +kernel)
    (show decodeAt instructions 126 = some statusOp by decide +kernel)
  have fetch1 := fetch_loaded code1 p1 (by decide +kernel)
    (show decodeAt instructions 128 = some retOp by decide +kernel)
  have grant0 := fetchPermission mid 126 exec p0 grants.baseAligned (by decide) (by decide +kernel)
  have grant1 := fetchPermission (statusOp.step mid) 128 exec1 p1 grants.baseAligned (by decide) (by decide +kernel)
  have result : execute program s = retOp.step (statusOp.step mid) := by
    rw [program, execute_append]
    rfl
  refine ⟨events, main, ?_⟩
  rw [result]
  exact .step fetch0 (by simpa [Op.accesses, scalar, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] using grant0)
    (.step fetch1 (by simpa [Op.accesses, scalar, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses] using grant1) (.nil _))

theorem path_public {base : Addr} {s t : CPU} {a b : List (List Access)}
    (first : Path (base := base) s a) (second : Path (base := base) t b)
    (same : SameLeafAddresses leaf s t) : a ++ returnEvents s = b ++ returnEvents t := by
  rw [leaf_fragment_public leaf first.main second.main same path_checked]
  have p : (beforeReturn s).pc = (beforeReturn t).pc := by rw [body_pc, body_pc, same.pc]
  simp [returnEvents, Op.accesses, scalar, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, p]

def localClobbers : List Reg := [5, 6, 10, 13, 14, 15, 16, 17, 28]

private def localTargets (op : Op) : Bool :=
  match op.target with
  | none => true
  | some r => localClobbers.contains r

private theorem execute_frame (ops : List Op) (s : CPU) (safe : ops.all localTargets = true)
    (r : Reg) (preserved : r ∉ localClobbers) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have avoids : op.target ≠ some r := by
      intro writes
      have included := safe.1
      simp only [localTargets, writes] at included
      exact preserved (List.contains_iff_mem.mp included)
    change (execute tail (op.step s)).reg r = s.reg r
    exact (ih _ safe.2).trans (op.keeps_register s r avoids)

set_option maxRecDepth 81108 in
theorem native_registers (s : CPU) (r : Reg) (preserved : r ∉ localClobbers) :
    (execute program s).reg r = s.reg r :=
  execute_frame program s (by decide +kernel) r preserved

end Crypto.X25519.MulA24.RISCV64
