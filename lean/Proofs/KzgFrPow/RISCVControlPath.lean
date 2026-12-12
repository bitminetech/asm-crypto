import Proofs.KzgFrPow.RISCVFragments
import Proofs.KzgFrPow.RISCVExponentPath

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse.RISCV64 (tablePrefix tableAddress scaled_index continueLoop decrement)

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations)

def TestSite.offset : TestSite → Nat
  | .scan => 0x60
  | .round => 0x8a

def TestSite.latchOffset : TestSite → Nat
  | .scan => 0x78
  | .round => 0xc8

def TestSite.displacement : TestSite → Addr
  | .scan => -26#64
  | .round => -74#64

def TestSite.latch (site : TestSite) : List Op := [decrement, continueLoop site.displacement]

set_option maxRecDepth 8192 in
theorem TestSite.path_checked (site : TestSite) :
    checkFragment .power site.offset (readExponent site) = true ∧
    checkFragment .power site.latchOffset site.latch = true := by
  cases site <;> decide +kernel

theorem table_data_address (s : CPU) (i : Fin 256) (index : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    let t := run (tablePrefix.take 3) s
    t.reg 5#5 = tableAddress s i.val ∧ t.mem = s.mem := by
  have slot : s.regs[19] = BitVec.ofNat 64 i.val := index
  simp (config := {decide := true}) [run, tablePrefix, Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, slot, scaled_index, BitVec.add_comm, tableAddress]

theorem TestSite.data (site : TestSite) (s : CPU) (i : Fin 256) (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (tableAddress s i.val) 8 = true) (aligned : (tableAddress s i.val).toNat % 8 = 0) :
    DataGrants (readExponent site) s := by
  have ready := table_data_address s i index
  let u := run (tablePrefix.take 3) s
  have load : (Access.read (u.reg 5#5 + 0#64) .double).permitted u.mem && true = true := by
    simp only [Crypto.RISCV64.Access.permitted, BitVec.add_zero, show u.reg 5#5 = _ from ready.1,
      show u.mem = _ from ready.2, Crypto.RISCV64.Width.bytes, aligned, read, beq_self_eq_true, Bool.and_true, decide_true]
  cases site <;> exact ⟨rfl, rfl, rfl, load, rfl, rfl, rfl, trivial⟩

theorem TestSite.replay (site : TestSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (code : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.power.bytes (Routine.power.address base) s)
    (i : Fin 256) (index : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (tableAddress s i.val) 8 = true) (aligned : (tableAddress s i.val).toNat % 8 = 0) :
    LinkedReplay base s (observations (readExponent site) s) (run (readExponent site) s) :=
  fragment_replay site.path_checked.1 pc code exec (site.data s i index read aligned)

theorem TestSite.latch_replay (site : TestSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.latchOffset)
    (code : LinkedCodeLoaded base s.mem) (exec : CodeGrants Routine.power.bytes (Routine.power.address base) s) :
    LinkedReplay base s (observations site.latch s) (runLatch site.displacement s) := by
  have data : DataGrants site.latch s := by cases site <;> exact ⟨rfl, rfl, trivial⟩
  exact fragment_replay site.path_checked.2 pc code exec data

theorem TestSite.control_keeps (site : TestSite) (s : CPU) (r : Reg) (outside : r ≠ 5#5) :
    (run (readExponent site) s).reg r = s.reg r := by
  apply run_keeps_register
  have targets : (readExponent site).map Op.registerTarget =
      [some 5#5, some 5#5, some 5#5, some 5#5, some 5#5, some 5#5, none] := by
    cases site <;> decide +kernel
  have each : ((readExponent site).map Op.registerTarget).all (· != some r) = true := by
    rw [targets]
    simp [Ne.symm outside]
  simpa only [List.all_map, Function.comp_def] using each

end Crypto.Kzg.FrPow.RISCV64
