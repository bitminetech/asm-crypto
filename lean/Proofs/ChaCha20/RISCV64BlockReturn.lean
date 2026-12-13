import Proofs.ChaCha20.RISCV64Finish

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU reg_put reg_advance reg_zero pc_put pc_advance memory_put memory_advance)

private theorem slot_registers :
    ∀ i : Fin 12, stackWord i.val ≠ 0 ∧ stackWord i.val ≠ 1#5 ∧ stackWord i.val ≠ 2#5 ∧
      ∀ j : Fin 12, i ≠ j → stackWord i.val ≠ stackWord j.val := by
  decide +kernel

private theorem reload_step (cpu : CPU) (i : Nat) :
    (restoreSlot i).step cpu = (cpu.advance 2).put (stackWord i)
      (cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i))) := rfl

set_option maxHeartbeats 3000000 in
private theorem reload_prefix (cpu : CPU) (n : Nat) (bounded : n ≤ 12) :
    let out := execute ((List.range n).map restoreSlot) cpu
    out.mem = cpu.mem ∧ out.pc = cpu.pc + BitVec.ofNat 64 (2 * n) ∧
      (∀ r, (∀ i : Nat, i < n → r ≠ stackWord i) → out.reg r = cpu.reg r) ∧
      (∀ i, i < n → out.reg (stackWord i) =
        cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i))) := by
  induction n with
  | zero => simp [execute]
  | succ n ih =>
    let mid := execute ((List.range n).map restoreSlot) cpu
    have report := ih (by omega)
    change mid.mem = _ ∧ mid.pc = _ ∧ _ at report
    have listStep : execute ((List.range (n + 1)).map restoreSlot) cpu = (restoreSlot n).step mid := by
      simp [mid, execute, List.range_succ, List.foldl_append]
    have inside : n < 12 := by omega
    have register := slot_registers ⟨n, inside⟩
    have stack : mid.reg 2#5 = cpu.reg 2#5 :=
      report.2.2.1 _ (fun j smaller => (slot_registers ⟨j, by omega⟩).2.2.1.symm)
    rw [listStep, reload_step, stack, report.1]
    refine ⟨report.1, ?_, ?_, ?_⟩
    · rw [pc_put, pc_advance, report.2.1]
      simp [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · intro r untouched
      rw [reg_put, if_neg (untouched n (by omega)), reg_advance]
      split
      · rename_i eq
        rw [eq, reg_zero]
      · exact report.2.2.1 r (fun j hj => untouched j (by omega))
    · intro i hi
      have valid : i < 12 := by omega
      have nz : stackWord i ≠ 0 := (slot_registers ⟨i, valid⟩).1
      rw [reg_put, if_neg nz]
      by_cases last : i = n
      · subst i
        simp
      · have different : stackWord i ≠ stackWord n :=
          (slot_registers ⟨i, valid⟩).2.2.2 ⟨n, inside⟩ (fun eq => last (congrArg Fin.val eq))
        rw [if_neg different, reg_advance]
        exact report.2.2.2 i (by omega)

private def retireFrame (mid : CPU) : CPU :=
  let status := mid.put keyReg 0#64
  let released := status.put 2#5 (mid.reg 2#5 + 96#64)
  {released with pc := mid.reg 1#5 &&& ~~~(1 : Addr)}

private theorem retire_effect (s : CPU) :
    execute (restoreCode.drop 12) s = retireFrame s := by
  have op :
      restoreCode.drop 12 =
        [.core (.scalar ⟨.addi keyReg 0#5 0#64, 2⟩), .core (.scalar ⟨.addi 2#5 2#5 96#64, 2⟩), .core (.scalar ⟨.ret, 2⟩)] := by decide +kernel
  rw [op]
  simp [execute, retireFrame, Op.step, HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, keyReg, Crypto.RISCV64.reg_zero]
  rfl

private theorem retire_frame (cpu mid : CPU)
    (frame : mid.reg 2#5 = cpu.reg 2#5) (link : mid.reg 1#5 = cpu.reg 1#5)
    (mem : mid.mem = cpu.mem)
    (saved : ∀ i < 12, mid.reg (stackWord i) = cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i))) :
    let out := retireFrame mid
    out.mem = cpu.mem ∧ out.pc = cpu.reg 1#5 &&& ~~~(1 : Addr) ∧
    out.reg 2#5 = cpu.reg 2#5 + 96#64 ∧
    (∀ i < 12, out.reg (stackWord i) = cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i))) ∧
    out.reg keyReg = 0#64 := by
  refine ⟨mem, by simp [retireFrame, link], ?_, ?_, ?_⟩
  · change ((mid.put keyReg 0#64).put 2#5 _).reg 2#5 = _
    simp [frame]
  · intro i hi
    change ((mid.put keyReg 0#64).put 2#5 _).reg (stackWord i) = _
    have p := slot_registers ⟨i, hi⟩
    simp only [reg_put, if_neg p.1, if_neg p.2.2.1]
    have diff : stackWord i ≠ keyReg := by
      have check : ∀ j : Fin 12, stackWord j.val ≠ keyReg := by decide +kernel
      exact check ⟨i, hi⟩
    rw [if_neg diff]
    exact saved i hi
  · change ((mid.put keyReg 0#64).put 2#5 _).reg keyReg = _
    simp (config := { decide := true }) [keyReg]

theorem restore_effect (cpu : CPU) :
    let out := execute restoreCode cpu
    out.mem = cpu.mem ∧ out.pc = cpu.reg 1#5 &&& ~~~(1 : Addr) ∧
    out.reg 2#5 = cpu.reg 2#5 + 96#64 ∧
    (∀ i < 12, out.reg (stackWord i) = cpu.mem.read64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i))) ∧
    out.reg keyReg = 0#64 := by
  let mid := execute ((List.range 12).map restoreSlot) cpu
  have shape : execute restoreCode cpu = execute (restoreCode.drop 12) mid := by
    simp only [restoreCode, execute, List.foldl_append]
    rfl
  rw [shape, retire_effect]
  have report := reload_prefix cpu 12 (by decide)
  have sp : mid.reg 2#5 = cpu.reg 2#5 :=
    report.2.2.1 _ (fun i hi => (slot_registers ⟨i, hi⟩).2.2.1.symm)
  have link : mid.reg 1#5 = cpu.reg 1#5 :=
    report.2.2.1 _ (fun i hi => (slot_registers ⟨i, hi⟩).2.1.symm)
  exact retire_frame cpu mid sp link report.1 report.2.2.2

end Crypto.ChaCha20.RISCV64
