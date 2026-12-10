import Proofs.BlsG1Add.RISCVStandardProbeStage
import Proofs.BlsG1Add.RISCVStandardFillPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5200000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def setupFill : List Op :=
  [scalar (.auipc 29 (-4096#64)) 4,scalar (.addi 29 29 326#64) 4,
   scalar (.addi 29 29 56#64) 4,scalar (.add 30 0 13) 2,scalar (.addi 7 0 6#64) 2]

def setupLoop : List Op :=
  [scalar (.add 29 0 13) 2,scalar (.addi 7 0 18#64) 2]

theorem setup_sites :
    checkFragment riscvSelectInstructions 162 (aesOps setupFill) = true ∧
    checkFragment riscvSelectInstructions 204 (aesOps setupLoop) = true := by decide +kernel

structure SetupFill (s t : CPU) : Prop where
  pc : t.pc = s.pc+16#64
  pool : t.reg 29#5 = s.pc-3714#64
  dst : t.reg 30#5 = s.reg 13#5
  count : t.reg 7#5 = 6#64
  memory : t.mem = s.mem
  stable : ∀ r : Reg, r ≠ 7#5 → r ≠ 29#5 → r ≠ 30#5 → t.reg r = s.reg r

theorem setup_fill (s : CPU) : SetupFill s (execute setupFill s) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  constructor
  all_goals try intro r a b c
  all_goals
    simp [setupFill,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,pc_advance,
      zero,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  all_goals try rfl
  all_goals split <;> simp_all [reg_zero]

structure SetupLoop (s t : CPU) : Prop where
  pc : t.pc = s.pc+4#64
  ptr : t.reg 29#5 = s.reg 13#5
  count : t.reg 7#5 = 18#64
  memory : t.mem = s.mem
  stable : ∀ r : Reg, r ≠ 7#5 → r ≠ 29#5 → t.reg r = s.reg r

theorem setup_loop (s : CPU) : SetupLoop s (execute setupLoop s) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  constructor
  all_goals try intro r a b
  all_goals
    simp [setupLoop,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,pc_advance,
      zero,BitVec.add_assoc]
  all_goals try rfl
  all_goals split <;> simp_all [reg_zero]

theorem fill_pool_address {initial s : CPU} (pc : s.pc = Image.selector.addr initial+162#64) :
    (execute setupFill s).reg 29#5 = (oneRegion initial).base := by
  rw [(setup_fill s).pool,pc]
  have offset (x : Addr) : x+42000#64+162#64-3714#64 = x+38448#64 := by bv_omega
  exact offset initial.pc

theorem fill_setup_path {initial s : CPU} (placed : Placed initial s) (pc : s.pc = Image.selector.addr initial+162#64) :
    Path initial s (observations (aesOps setupFill) s) (execute setupFill s) := by
  have path := Path.one placed Image.selector setup_sites.1 pc (DataGrants.no_memory _ _ (by decide +kernel))
  have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps setupFill) s =
      execute setupFill s := Crypto.AES128CTR.RISCV64.run_core _ _
  rw [ran] at path
  exact path

theorem loop_setup_path {initial s : CPU} (placed : Placed initial s) (pc : s.pc = Image.selector.addr initial+204#64) :
    Path initial s (observations (aesOps setupLoop) s) (execute setupLoop s) := by
  have path := Path.one placed Image.selector setup_sites.2 pc (DataGrants.no_memory _ _ (by decide +kernel))
  have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps setupLoop) s =
      execute setupLoop s := Crypto.AES128CTR.RISCV64.run_core _ _
  rw [ran] at path
  exact path

end Crypto.BlsG1Add.Standard.RISCV64
