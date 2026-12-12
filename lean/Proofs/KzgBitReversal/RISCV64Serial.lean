import Proofs.KzgBitReversal.RISCV64Scan

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def invocationCode (bits stride : Nat) : List Op :=
  [zeroSize] ++ (if stride = 0 then []
    else setupLog ++ logCode bits ++ setupIndex ++ scanCode bits stride (2 ^ bits) 0) ++ finish

structure SerialResult (bits stride : Nat) (s out : CPU) : Prop where
  values : entries (bits := bits) (stride := stride) (s.reg 10#5) out.mem.read8 =
    reference (entries (s.reg 10#5) s.mem.read8)
  status : out.reg 10#5 = 0
  returns : out.pc = s.reg 1#5 &&& ~~~(1 : Addr)

theorem finish_effect (s : CPU) :
    let out := execute finish s
    out.reg 10#5 = 0 ∧ out.pc = s.reg 1#5 &&& ~~~(1 : Addr) ∧ out.mem = s.mem := by
  simp [finish, execute, clearStatus, returnOp, Op.step, scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put]

private theorem sameReg {s t : CPU} (same : s.regs = t.regs) (r : Reg) :
    s.reg r = t.reg r := by simp only [Crypto.RISCV64.CPU.reg, same]

private theorem guard_memory (s : CPU) : (execute [zeroSize] s).mem = s.mem :=
  (zero_size_effect s).2.2

private theorem guard_reg (s : CPU) (r : Reg) : (execute [zeroSize] s).reg r = s.reg r :=
  sameReg (zero_size_effect s).2.1 r

private theorem setup_log_frame (s : CPU) (r : Reg) (kept : r ≠ 5#5 ∧ r ≠ 6#5) :
    (execute setupLog s).reg r = s.reg r :=
  list_register_frame setupLog s r [5#5, 6#5] (by decide +kernel) (by simpa [kept.1, kept.2])

private theorem setup_index_frame (s : CPU) (r : Reg) (kept : r ≠ 13#5 ∧ r ≠ 14#5) :
    (execute setupIndex s).reg r = s.reg r :=
  list_register_frame setupIndex s r [13#5, 14#5] (by decide +kernel) (by simpa [kept.1, kept.2])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem serial_call (bits stride : Nat) (s : CPU) (bitsFit : bits < 64)
    (strideFit : stride < 2 ^ 64) (multiple : stride % 16 = 0)
    (extent : 2 ^ bits * stride ≤ 2 ^ 64)
    (size : s.reg 12#5 = BitVec.ofNat 64 stride) (length : s.reg 11#5 = BitVec.ofNat 64 (2 ^ bits)) :
    SerialResult bits stride s (execute (invocationCode bits stride) s) := by
  by_cases empty : stride = 0
  · subst stride
    rw [invocationCode, if_pos rfl, List.append_nil, execute_append]
    have result := finish_effect (execute [zeroSize] s)
    exact ⟨by funext row byte; exact Fin.elim0 byte, result.1,
      result.2.1.trans (congrArg (fun link : Addr => link &&& ~~~(1 : Addr)) (guard_reg s 1#5))⟩
  · let checked := execute [zeroSize] s
    let prepared := execute setupLog checked
    let logged := runLog bits prepared
    let ready := execute setupIndex logged
    let completed := execute (scanCode bits stride (2 ^ bits) 0) ready
    obtain ⟨_, zero, power, prepareMem⟩ := setup_log checked
    have pending : prepared.reg 6#5 = BitVec.ofNat 64 (2 ^ bits) :=
      power.trans ((guard_reg s 11#5).trans length)
    have logarithm := log_loop bits prepared bitsFit pending
    obtain ⟨_, logValue, initialIndex, indexMem⟩ := setup_index logged
    have count : ready.reg 13#5 = BitVec.ofNat 64 bits := by
      rw [logValue, logarithm.value, zero, BitVec.zero_add]
    have saved (r : Reg) (outside : r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 13#5 ∧ r ≠ 14#5) :
        ready.reg r = s.reg r :=
      (setup_index_frame logged r outside.2.2).trans
        ((log_register_frame bits prepared r ⟨outside.1, outside.2.1⟩).trans
          ((setup_log_frame checked r ⟨outside.1, outside.2.1⟩).trans (guard_reg s r)))
    have memory : ready.mem = s.mem :=
      indexMem.trans (logarithm.memory.trans (prepareMem.trans (guard_memory s)))
    have boot : ScanReady bits stride 0 ready :=
      ⟨initialIndex, (saved 12#5 (by decide)).trans size, count, (saved 11#5 (by decide)).trans length⟩
    let source := entries (bits := bits) (stride := stride) (s.reg 10#5) s.mem.read8
    have before : PrefixCorrect source (entries (ready.reg 10#5) ready.mem.read8) 0 := by
      rw [saved 10#5 (by decide), memory]
      exact prefix_empty source
    have scan := scan_effect (2 ^ bits) 0 ready bitsFit strideFit (Nat.pos_of_ne_zero empty) multiple
      extent (Nat.zero_add _) boot source before
    rw [invocationCode, if_neg empty, execute_append, execute_append, execute_append, execute_append,
      execute_append, execute_loop_code]
    change SerialResult bits stride s (execute finish completed)
    have result := finish_effect completed
    refine ⟨?_, result.1, result.2.1.trans ?_⟩
    · rw [result.2.2]
      funext row
      have inside : first bits row < 0 + 2 ^ bits := by
        rw [Nat.zero_add]
        exact lt_of_le_of_lt (Nat.min_le_left _ _) row.isLt
      have value := scan.result row
      rw [if_pos inside, saved 10#5 (by decide)] at value
      exact value
    · exact congrArg (fun link : Addr => link &&& ~~~(1 : Addr))
        (scan.link.trans (saved 1#5 (by decide)))

end Crypto.KzgBitReversal.RISCV64
