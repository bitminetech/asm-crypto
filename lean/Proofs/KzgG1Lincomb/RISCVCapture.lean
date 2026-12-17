import Proofs.KzgG1Lincomb.RISCVExit

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


structure Context where
  entry : CPU
  n : Nat
  size : Nat

abbrev Context.frame (c : Context) := layoutAt c.entry
abbrev Context.req (c : Context) := request c.entry c.n c.size
abbrev Context.base (c : Context) := c.entry.pc
def captured (c : Context) := execute setup c.entry
open Crypto.X25519.Invert.RISCV64 (Op)
def pointers := setupOps.drop 14
theorem capture_bytes : setup = saveCode ++ pointers := by decide +kernel
def entryEvents (c : Context) := observations setup c.entry

set_option maxHeartbeats 10000000

theorem pointer_effect (s : CPU) :
    let t := execute pointers s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.mem.read64 (s.reg 13#5) < 37160#64 + (s.mem.read64 (s.reg 12#5) <<< 5) then 478#64 else 38#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 14#5 ∧
    t.reg 18#5 = s.reg 10#5 ∧
    t.reg 19#5 = s.mem.read64 (s.reg 12#5) ∧
    t.reg 20#5 = s.reg 13#5 + 8#64 ∧
    t.reg 21#5 = s.reg 13#5 + (8#64 + (s.mem.read64 (s.reg 12#5) <<< 5)) ∧
    t.reg 11#5 = s.reg 11#5 ∧
    t.reg 10#5 = 1#64 := by
  simp (config := {decide := true}) [pointers,setupOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    Crypto.RISCV64.Width.load,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega

#print axioms pointer_effect
end Crypto.Kzg.G1Lincomb.RISCV64
