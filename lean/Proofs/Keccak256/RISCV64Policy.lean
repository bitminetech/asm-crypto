import Proofs.Keccak256.RISCV64RoundTrace
import Proofs.HMACSHA256.RISCV64Program

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Access CPU Memory Width)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (local_perm local_permissions local_protected)

theorem Op.mem_permissions (op : Op) (s : CPU) (a : Addr) (n : Nat) :
    (op.step s).mem.canWrite a n = s.mem.canWrite a n ∧
    (s.mem.canRead a n = true → (op.step s).mem.canRead a n = true) := by
  cases op with
  | core i => exact local_permissions s i a n
  | xorImmediate => exact ⟨rfl, id⟩

theorem Op.mem_perm (op : Op) (s : CPU) (a : Addr) : (op.step s).mem.perm a = s.mem.perm a := by
  cases op with
  | core i => exact local_perm s i a
  | xorImmediate => rfl

theorem Op.protect (op : Op) (s : CPU) (a : Addr)
    (access : (op.observations s).all (allowed s) = true)
    (readonly : ((s.mem.perm a).w && !(s.mem.perm a).x) = false) :
    (op.step s).mem.cells a = s.mem.cells a := by
  cases op with
  | xorImmediate => rfl
  | core i =>
    apply local_protected s i a _ readonly
    cases i <;> exact access

theorem Op.keeps_grant (op : Op) (s : CPU) (a : Access) (before : allowed s a = true) :
    allowed (op.step s) a = true := by
  cases a with
  | fetch address bytes =>
    have perms : (op.step s).mem.canExec address bytes = s.mem.canExec address bytes := by
      clear before
      unfold Arm64.Memory.canExec
      induction bytes generalizing address with
      | zero => rfl
      | succ n ih => simp only [Arm64.Memory.allPerm, op.mem_perm, ih]
    simpa only [allowed, Access.permitted, perms] using before
  | read address size =>
    simp only [allowed, Access.permitted, Bool.and_eq_true] at before ⊢
    exact ⟨before.1, (op.mem_permissions s address size.bytes).2 before.2⟩
  | write address size =>
    simpa only [allowed, Access.permitted, (op.mem_permissions s address size.bytes).1] using before

/-- The abstract memory used for the caller proof maps the image read-only. -/
def ImageReadOnly (base : Addr) (s : CPU) : Prop :=
  ∀ j < byteLength instructions, let p := s.mem.perm (base + BitVec.ofNat 64 j); (p.w && !p.x) = false

theorem AddressPath.execute {base : Addr} {cpu : CPU} {code : List Op}
    (path : AddressPath base cpu code) (image : loaded base cpu) (protect : ImageReadOnly base cpu)
    (permitted : (observations code cpu).all (allowed cpu) = true) :
    Execution base cpu code (observations code cpu) (runRoundCode code cpu) := by
  induction path with
  | nil => exact .nil _
  | @step s offset op tail pc fits decoded _ ih =>
    simp only [observations, List.all_append, Bool.and_eq_true] at permitted
    have nextImage : loaded base (op.step s) := by
      intro i hi
      let p := base + BitVec.ofNat 64 i
      have cell := op.protect s p permitted.1 (protect i hi)
      exact (congrArg UInt8.ofBitVec (read8_of_cell p cell)).trans (image i hi)
    have nextProtect : ImageReadOnly base (op.step s) := by
      intro i hi
      have atByte := op.mem_perm s (base + BitVec.ofNat 64 i)
      dsimp only at *
      rw [atByte]
      exact protect i hi
    have nextAccess : (observations tail (op.step s)).all (allowed (op.step s)) = true := by
      apply List.all_eq_true.mpr
      intro a occurs
      exact op.keeps_grant s a (List.all_eq_true.mp permitted.2 a occurs)
    exact .step (fetch_loaded image pc fits decoded) permitted.1 (ih nextImage nextProtect nextAccess)

def AccessBound (reads writes exec : Addr → Prop) : Access → Prop
  | .fetch p n => ∀ i < n, exec (p + BitVec.ofNat 64 i)
  | .read p size => ∀ i < size.bytes, reads (p + BitVec.ofNat 64 i)
  | .write p size => ∀ i < size.bytes, writes (p + BitVec.ofNat 64 i)

theorem access_within {cpu : CPU} {reads writes exec : Addr → Prop}
    (readBound : ∀ p, (cpu.mem.perm p).r = true → reads p)
    (writeBound : ∀ p, ((cpu.mem.perm p).w && !(cpu.mem.perm p).x) = true → writes p)
    (execBound : ∀ p, (cpu.mem.perm p).x = true → exec p)
    {access : Access} (checked : allowed cpu access = true) : AccessBound reads writes exec access := by
  cases access with
  | fetch p n =>
    intro i hi
    apply execBound
    exact (allPerm_true_iff cpu.mem (·.x) p n).mp (Bool.and_eq_true_iff.mp checked).2 i hi
  | read p w =>
    intro i hi
    apply readBound
    have read := (Bool.and_eq_true_iff.mp checked).2
    exact (allPerm_true_iff cpu.mem (·.r) p w.bytes).mp (Bool.and_eq_true_iff.mp read).1 i hi
  | write p w =>
    intro i hi
    apply writeBound
    exact (allPerm_true_iff cpu.mem (fun q => q.w && !q.x) p w.bytes).mp
      (Bool.and_eq_true_iff.mp checked).2 i hi

theorem Execution.memory_safe {base : Addr} {s out : CPU} {code : List Op} {events : List Access}
    (run : Execution base s code events out) {reads writes exec : Addr → Prop}
    (readBound : ∀ p, (s.mem.perm p).r = true → reads p)
    (writeBound : ∀ p, ((s.mem.perm p).w && !(s.mem.perm p).x) = true → writes p)
    (execBound : ∀ p, (s.mem.perm p).x = true → exec p) :
    ∀ event ∈ events, AccessBound reads writes exec event := by
  induction run with
  | nil s => simp
  | @step s out op code events instruction permits _ ih =>
    intro event seen
    rcases List.mem_append.mp seen with here | there
    · exact access_within readBound writeBound execBound (List.all_eq_true.mp permits _ here)
    · exact ih (fun p read => readBound p (by rwa [← op.mem_perm s p]))
        (fun p write => writeBound p (by rwa [← op.mem_perm s p]))
        (fun p exec => execBound p (by rwa [← op.mem_perm s p])) event there

end Crypto.Keccak256.RISCV64
