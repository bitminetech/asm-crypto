import Proofs.Poly1305.RISCV64BlocksSerial
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access Width Reg)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

def dataEvents : List Op → CPU → List Access
  | [], _ => []
  | op :: rest, s => (op.accesses s).drop 1 ++ dataEvents rest (op.step s)

theorem dataEvents_append (a b : List Op) (s : CPU) :
    dataEvents (a ++ b) s = dataEvents a s ++ dataEvents b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, dataEvents, ih, List.append_assoc, execute, List.foldl_cons]

theorem execute_perm (ops : List Op) (s : CPU) (p : Addr) :
    (execute ops s).mem.perm p = s.mem.perm p := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change (execute rest (op.step s)).mem.perm p = _
    rw [ih, op.permissions]

theorem execute_grants (ops : List Op) (s : CPU) (p : Addr) (n : Nat) :
    (execute ops s).mem.canWrite p n = s.mem.canWrite p n ∧
      (s.mem.canRead p n = true → (execute ops s).mem.canRead p n = true) := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, id⟩
  | cons op tail ih =>
    have front := op.memory_grants s p n
    have rest := ih (op.step s)
    exact ⟨rest.1.trans front.1, fun r => rest.2 (front.2 r)⟩

theorem data_grants_of_events (ops : List Op) (s : CPU)
    (all : ∀ a ∈ dataEvents ops s, a.permitted s.mem = true) : DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    refine ⟨List.all_eq_true.mpr (fun a ha => all a (List.mem_append_left _ ha)), ih _ ?_⟩
    intro a ha
    have allowed := all a (List.mem_append_right _ ha)
    cases a with
    | fetch p n =>
      simpa only [Access.permitted, Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s)] using allowed
    | read p w =>
      simp only [Access.permitted, Bool.and_eq_true] at allowed ⊢
      exact ⟨allowed.1, (op.memory_grants s p w.bytes).2 allowed.2⟩
    | write p w =>
      simpa only [Access.permitted, (op.memory_grants s p w.bytes).1] using allowed

theorem aligned_add (p off : Addr) (aligned : p.toNat % 8 = 0) (delta : off.toNat % 8 = 0) :
    (p + off).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

theorem aligned_stack (s : CPU) (aligned : (s.reg 2#5).toNat % 16 = 0) : (stackFloor s).toNat % 8 = 0 := by
  rw [stackFloor, BitVec.toNat_sub]
  change _ % 16 = 0 at aligned
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

private theorem read_double {m : Arm64.Memory} {p : Addr} (align : p.toNat % 8 = 0)
    (read : m.canRead p 8 = true) : (Access.read p .double).permitted m = true := by
  simp [Access.permitted, Width.bytes, align, read]

private theorem write_double {m : Arm64.Memory} {p : Addr} (align : p.toNat % 8 = 0)
    (write : m.canWrite p 8 = true) : (Access.write p .double).permitted m = true := by
  simp [Access.permitted, Width.bytes, align, write]

theorem guard_data (s : CPU) : dataEvents blocksGuard s = [] := rfl

theorem zero_data (s : CPU) : dataEvents (blocksGuard.take 1) s = [] := rfl

theorem full_data (s : CPU) : dataEvents (blocksGuard.drop 1) s = [] := rfl

theorem clear_data (s : CPU) :
    dataEvents clearTail s = [.write (s.reg 2#5) .double, .write (s.reg 2#5 + 8#64) .double] := by
  simp [dataEvents, clearTail, scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

theorem copy_data (s : CPU) : dataEvents copyTailByte s =
    [.read (s.reg 11#5 + s.reg 6#5) .byte, .write (s.reg 2#5 + s.reg 6#5) .byte] := by
  simp (config := {decide := true}) [dataEvents, copyTailByte, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

theorem select_data (s : CPU) : dataEvents selectTail s = [] := rfl

theorem input_data (s : CPU) :
    dataEvents blockInput s = [.read (s.reg 11#5) .double, .read (s.reg 11#5 + 8#64) .double] := by
  simp (config := {decide := true}) [dataEvents, blockInput, scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

private def dataBase (i : Op) : Option Reg :=
  match i with
  | .core (.core (.scalar ⟨.load _ _ r _, _⟩)) | .core (.core (.scalar ⟨.store _ _ r _, _⟩)) => some r
  | _ => none

private theorem no_data (i : Op) (s : CPU) (empty : dataBase i = none) : (i.accesses s).drop 1 = [] := by
  cases i with
  | mul | sltu => rfl
  | core i =>
    cases i with
    | addImmediateWord => rfl
    | core op => cases op with
      | scalar info =>
        cases info with
        | mk op width => cases op <;> first | rfl | cases empty
      | _ => rfl

private theorem empty_data (ops : List Op) (s : CPU) (empty : ops.all (fun i => (dataBase i).isNone) = true) :
    dataEvents ops s = [] := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at empty
    rw [dataEvents, no_data op s (Option.isNone_iff_eq_none.mp empty.1), ih _ empty.2]
    rfl

private theorem no_writes_register (ops : List Op) (s : CPU) (r : Reg)
    (unchanged : ops.all (fun i => !(i.target == some r)) = true) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at unchanged
    change (execute tail (op.step s)).reg r = _
    rw [ih _ unchanged.2, op.keeps_register s r unchanged.1]

theorem arithmetic_data (s : CPU) : dataEvents (blockAdd ++ blockMultiply ++ blockFold) s =
    [.read (s.reg 2#5 + 16#64) .double] := by
  let front := blockAdd.take 8
  let rest := blockAdd.drop 9 ++ blockMultiply ++ blockFold
  let read := scalar (.load .double 30#5 2#5 16#64) 2
  have split : blockAdd ++ blockMultiply ++ blockFold = front ++ read :: rest := rfl
  rw [split, dataEvents_append, empty_data front s (by decide +kernel)]
  simp only [List.nil_append, dataEvents]
  rw [empty_data rest _ (by decide +kernel)]
  have sp := no_writes_register front s 2#5 (by decide +kernel)
  change [Access.read ((execute front s).reg 2#5 + 16#64) .double] = _
  rw [sp]

theorem repeat_data (s : CPU) : dataEvents [repeatBlocks] s = [] := rfl

theorem finish_data (s : CPU) : dataEvents blocksFinish s =
    [.write (s.reg 10#5) .double, .write (s.reg 10#5 + 8#64) .double, .write (s.reg 10#5 + 16#64) .double] := by
  simp [dataEvents, blocksFinish, scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

theorem enter_data (s : CPU) : dataEvents blocksEnter s =
    [.read (s.reg 12#5 + 8#64) .double, .read (s.reg 12#5) .double,
      .write (stackFloor s + 16#64) .double, .read (s.reg 10#5) .double, .read (s.reg 10#5 + 8#64) .double,
      .read (s.reg 10#5 + 16#64) .double, .read (s.reg 10#5 + 24#64) .double,
      .read (s.reg 10#5 + 32#64) .double, .read (s.reg 10#5 + 40#64) .double] := by
  simp (config := {decide := true}) [dataEvents, blocksEnter, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, stackFloor, BitVec.sub_eq_add_neg]

structure CycleGrants (s : CPU) : Prop where
  stack : (s.reg 2#5).toNat % 8 = 0
  source : (s.reg 11#5).toNat % 8 = 0
  stackRead : ∀ i w, i + w ≤ 24 → s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 i) w = true
  stackWrite : ∀ i w, i + w ≤ 16 → s.mem.canWrite (s.reg 2#5 + BitVec.ofNat 64 i) w = true
  sourceRead : ∀ i w, i + w ≤ remaining s → s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 i) w = true

theorem CycleGrants.after {s t : CPU} {pad : Bool} {ops : List Op} (same : t = execute ops s)
    (next : CycleResult s t pad) (grants : CycleGrants s) : CycleGrants t := by
  have permissions (p : Addr) (n : Nat) :
      t.mem.canWrite p n = s.mem.canWrite p n ∧
        (s.mem.canRead p n = true → t.mem.canRead p n = true) := same ▸ execute_grants _ _ _ _
  have src : (if 16 ≤ remaining s then s.reg 11#5 else s.reg 2#5).toNat % 8 = 0 := by
    split <;> first | exact grants.source | exact grants.stack
  refine ⟨next.sp.symm ▸ grants.stack, by rw [next.source]; exact aligned_add _ _ src (by decide), ?_, ?_, ?_⟩
  · intro i w hi
    rw [next.sp]
    exact (permissions _ _).2 (grants.stackRead _ _ hi)
  · intro i w hi
    rw [next.sp, (permissions _ _).1]
    exact grants.stackWrite _ _ hi
  · intro i w hi
    have count := next.count
    rw [count] at hi
    rw [next.source]
    apply (permissions _ _).2
    by_cases full : 16 ≤ remaining s
    · rw [if_pos full, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact grants.sourceRead (16 + i) w (by omega)
    · rw [if_neg full]
      have zero : i = 0 ∧ w = 0 := by omega
      obtain ⟨rfl, rfl⟩ := zero
      rfl

theorem clear_granted (s : CPU) (grants : CycleGrants s) : DataGrants clearTail s := by
  apply data_grants_of_events
  rw [clear_data]
  intro a seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl
  · apply write_double grants.stack
    simpa only [BitVec.add_zero] using grants.stackWrite 0 8 (by decide)
  · exact write_double (aligned_add _ _ grants.stack (by decide)) (grants.stackWrite 8 8 (by decide))

theorem copy_granted (s : CPU) (fits : (s.reg 6#5).toNat < remaining s)
    (short : remaining s < 16) (grants : CycleGrants s) : DataGrants copyTailByte s := by
  apply data_grants_of_events
  rw [copy_data]
  have index : BitVec.ofNat 64 (s.reg 6#5).toNat = s.reg 6#5 := by simp
  intro a seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl <;> simp only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
  · rw [← index]
    exact grants.sourceRead _ 1 (by omega)
  · rw [← index]
    exact grants.stackWrite _ 1 (by omega)

theorem input_granted (s : CPU) (aligned : (s.reg 11#5).toNat % 8 = 0)
    (source : ∀ i, i + 8 ≤ 16 → s.mem.canRead (s.reg 11#5 + BitVec.ofNat 64 i) 8 = true) :
    DataGrants blockInput s := by
  apply data_grants_of_events
  rw [input_data]
  intro a seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl
  · apply read_double aligned
    simpa only [BitVec.add_zero] using source 0 (by decide)
  · exact read_double (aligned_add _ _ aligned (by decide)) (source 8 (by decide))

theorem arithmetic_granted (s : CPU) (aligned : (s.reg 2#5).toNat % 8 = 0)
    (read : s.mem.canRead (s.reg 2#5 + 16#64) 8 = true) :
    DataGrants (blockAdd ++ blockMultiply ++ blockFold) s := by
  apply data_grants_of_events
  rw [arithmetic_data]
  intro a seen
  have eq := List.mem_singleton.mp seen
  subst a
  exact read_double (aligned_add _ _ aligned (by decide)) read

theorem finish_granted (s : CPU) (aligned : (s.reg 10#5).toNat % 8 = 0)
    (writes : ∀ i < 3, s.mem.canWrite (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    DataGrants blocksFinish s := by
  apply data_grants_of_events
  rw [finish_data]
  intro a seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  · apply write_double aligned
    simpa only [Nat.mul_zero, BitVec.add_zero] using writes 0 (by decide)
  · exact write_double (aligned_add _ _ aligned (by decide)) (writes 1 (by decide))
  · exact write_double (aligned_add _ _ aligned (by decide)) (writes 2 (by decide))

theorem enter_granted (s : CPU) (aligned : (s.reg 10#5).toNat % 8 = 0)
    (stack : (stackFloor s).toNat % 8 = 0)
    (control : (s.reg 12#5).toNat % 8 = 0)
    (controlLow : s.mem.canRead (s.reg 12#5) 8 = true)
    (controlHigh : s.mem.canRead (s.reg 12#5 + 8#64) 8 = true)
    (write : s.mem.canWrite (stackFloor s + 16#64) 8 = true)
    (reads : ∀ i < 6, s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) 8 = true) :
    DataGrants blocksEnter s := by
  apply data_grants_of_events
  rw [enter_data]
  intro a seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact read_double (aligned_add _ _ control (by decide)) controlHigh
  · exact read_double control controlLow
  · exact write_double (aligned_add _ _ stack (by decide)) write
  · apply read_double aligned
    simpa only [Nat.mul_zero, BitVec.add_zero] using reads 0 (by decide)
  · exact read_double (aligned_add _ _ aligned (by decide)) (reads 1 (by decide))
  · exact read_double (aligned_add _ _ aligned (by decide)) (reads 2 (by decide))
  · exact read_double (aligned_add _ _ aligned (by decide)) (reads 3 (by decide))
  · exact read_double (aligned_add _ _ aligned (by decide)) (reads 4 (by decide))
  · exact read_double (aligned_add _ _ aligned (by decide)) (reads 5 (by decide))

end Crypto.Poly1305.RISCV64
