import Models.KzgFrInverseQualifiedImage
import Proofs.KzgFrPow.RISCVLinkedCode
import Proofs.X25519Invert.RISCV64Fragments

set_option autoImplicit false

namespace Crypto.Kzg.FrInverse.Qualified.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Keccak256 (DecodedBytes)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrPow.RISCV64 (decodeChunk)

def powerBase (base : Addr) := base + BitVec.ofInt 64 riscvPowerDelta
def exponentBase (base : Addr) := base + BitVec.ofNat 64 riscvExponentDelta

def moveResult : Op := scalar (.add 12 0 11) 2
def highAddress : Op := scalar (.auipc 11 0x4000) 4
def lowAddress : Op := scalar (.addi 11 11 0x3b8) 4
def tailJump : Op := scalar (.jump (BitVec.ofInt 64 (riscvPowerDelta - 10))) 2

def moveSite : DecodedBytes decodeChunk Op.width riscvPrefix 0 0 moveResult :=
  ⟨[], #[0x2e, 0x86], _, rfl, rfl, by decide +kernel, rfl⟩

def highSite : DecodedBytes decodeChunk Op.width riscvPrefix 0 2 highAddress :=
  ⟨[#[0x2e, 0x86]], #[0x97, 0x45, 0x00, 0x00], _, rfl, rfl, by decide +kernel, rfl⟩

def lowSite : DecodedBytes decodeChunk Op.width riscvPrefix 0 6 lowAddress :=
  ⟨[#[0x2e, 0x86], #[0x97, 0x45, 0x00, 0x00]], #[0x93, 0x85, 0x85, 0x3b], _, rfl, rfl, by decide +kernel, rfl⟩

def jumpSite : DecodedBytes decodeChunk Op.width riscvPrefix 0 10 tailJump :=
  ⟨[#[0x2e, 0x86], #[0x97, 0x45, 0x00, 0x00], #[0x93, 0x85, 0x85, 0x3b]],
    #[0xc5, 0xbd], [], rfl, rfl, by decide +kernel, rfl⟩

def moved (s : CPU) := moveResult.step s
def high (s : CPU) := highAddress.step (moved s)
def low (s : CPU) := lowAddress.step (high s)
def entered (s : CPU) := tailJump.step (low s)

theorem entered_pc (s : CPU) : (entered s).pc = powerBase s.pc := by
  change s.pc + 2#64 + 4#64 + 4#64 + BitVec.ofInt 64 (riscvPowerDelta - 10) = _
  simp only [BitVec.add_assoc, powerBase]
  congr 1

local macro "prefix_effect" : tactic =>
  `(tactic| simp (config := {decide := true}) [entered, low, high, moved, tailJump, lowAddress, highAddress,
     moveResult, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
     Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
     Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, Crypto.RISCV64.reg_zero,
     Vector.set_set, BitVec.add_assoc, exponentBase, riscvExponentDelta, *])

theorem entered_source (s : CPU) : (entered s).reg 10 = s.reg 10 := by prefix_effect
theorem entered_result (s : CPU) : (entered s).reg 12 = s.reg 11 := by prefix_effect
theorem entered_exponent (s : CPU) : (entered s).reg 11 = exponentBase s.pc := by prefix_effect
theorem entered_saved (s : CPU) (r : Crypto.RISCV64.Reg) (a : r ≠ 11) (b : r ≠ 12) :
    (entered s).reg r = s.reg r := by
  have ra : r.toNat ≠ 11 := fun h => a (BitVec.eq_of_toNat_eq h)
  have rb : r.toNat ≠ 12 := fun h => b (BitVec.eq_of_toNat_eq h)
  prefix_effect
  simp [Vector.getElem_set, Ne.symm ra, Ne.symm rb]
theorem entered_mem (s : CPU) : (entered s).mem = s.mem := by prefix_effect

def prefixEvents (base : Addr) : List (List Access) :=
  [[.fetch base 2], [.fetch (base + 2) 4], [.fetch (base + 6) 4], [.fetch (base + 10) 2]]

end Crypto.Kzg.FrInverse.Qualified.RISCV64
