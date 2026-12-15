import Proofs.Secp256k1PublicKey.RISCVCalls
import Proofs.Secp256k1PointAdd.RISCVCopy

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Secp256k1.PointAdd.RISCV64 (CopyLayout Copied copies source destination copy_prefix)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly execute_liftPoly)

set_option maxRecDepth 17000
set_option maxHeartbeats 4000000

def storeScalar : List Op :=
  [scalar (.store .double 14 2 0) 2, scalar (.store .double 15 2 8) 2,
   scalar (.store .double 16 2 16) 2, scalar (.store .double 17 2 24) 2]

def locate (disp : Addr) : List Op :=
  [scalar (.auipc 6 0x3000#64) 4, scalar (.addi 6 6 disp) 4]

def copyGenerator : CopyLayout := ⟨6, 2, 0, 32, 4, 2, by decide, by decide⟩
def copyUnit : CopyLayout := ⟨6, 2, 40, 96, 4, 2, by decide, by decide⟩

def setupMul : List Op :=
  storeScalar ++ locate (-0x3bc#64) ++ liftPoly (copies copyGenerator 8) ++
    locate (-0x4c4#64) ++ liftPoly (copies copyUnit 4)

theorem setup_bytes : span 130 32 = setupMul := by decide +kernel

structure ScalarStored (s t : CPU) : Prop where
  pc : t.pc = s.pc + 8#64
  regs : t.regs = s.regs
  memory : t.mem = writeWords s.mem (s.reg 2#5) (fun i => s.reg (BitVec.ofNat 5 (14 + i))) 4

set_option linter.unusedSimpArgs false in
theorem scalar_stored (s : CPU) : ScalarStored s (execute storeScalar s) := by
  constructor <;> simp (config := {decide := true}) [storeScalar, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, CPU.advance, CPU.reg, CPU.write, writeWords, BitVec.add_assoc]

structure Located (disp : Addr) (s t : CPU) : Prop where
  pc : t.pc = s.pc + 8#64
  table : t.reg 6#5 = s.pc + 0x3000#64 + disp
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 18#5 = s.reg 18#5
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem located (s : CPU) (disp : Addr) : Located disp s (execute (locate disp) s) := by
  constructor <;> simp (config := {decide := true}) [locate, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

theorem copied_generator (s : CPU) (src : (source copyGenerator s).Valid) (dst : (destination copyGenerator s).Valid)
    (separate : (destination copyGenerator s).Disjoint (source copyGenerator s)) :
    Copied copyGenerator s (execute (liftPoly (copies copyGenerator 8)) s) 8 := by
  rw [execute_liftPoly]
  exact copy_prefix _ _ _ (by decide) src dst separate

theorem copied_unit (s : CPU) (src : (source copyUnit s).Valid) (dst : (destination copyUnit s).Valid)
    (separate : (destination copyUnit s).Disjoint (source copyUnit s)) :
    Copied copyUnit s (execute (liftPoly (copies copyUnit 4)) s) 4 := by
  rw [execute_liftPoly]
  exact copy_prefix _ _ _ (by decide) src dst separate

end Crypto.Secp256k1.PublicKey.RISCV64
