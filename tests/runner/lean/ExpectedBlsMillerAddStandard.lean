import Proofs.BlsMillerAdd.RISCVEqual
import Proofs.BlsMillerAdd.Reference

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

open Crypto.Baseline
namespace Crypto.BlsMillerAdd

open EthLib.Cryptography.Bls (G2 Fp Fp2 Fp12)

example (t : G2) (xq yq : Fp2) (xp yp : Fp) (f : Fp12) :
    ((chord t xq yq xp yp).next, f * (chord t xq yq xp yp).line) =
      EthLib.Cryptography.Bls.millerAdd t xq yq xp yp f := ethlib t xq yq xp yp f

namespace RISCV64

open Crypto.BlsMiller (readP readQ)
open Crypto.BlsG2Double (readPoint pointValue)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (StateAgrees SystemRegistersAgree RAMWindow)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

example : Stateless.Equal specification.requirements := bls_miller_add.equal

example {base} (c : Caller base) :
    c.cpu.pc = base ∧ (locations c.cpu).bank .state = ⟨c.cpu.reg 10,288⟩ ∧
    (c.cpu.reg 10).toNat % 8 = 0 ∧
    (locations c.cpu).bank .affine = ⟨c.cpu.reg 11,192⟩ ∧ (c.cpu.reg 11).toNat % 8 = 0 ∧
    (locations c.cpu).scalar = ⟨c.cpu.reg 12,96⟩ ∧ (c.cpu.reg 12).toNat % 8 = 0 ∧
    (locations c.cpu).bank .line = ⟨c.cpu.reg 13,288⟩ ∧ (c.cpu.reg 13).toNat % 8 = 0 ∧
    ((locations c.cpu).bank .state).Disjoint ((locations c.cpu).bank .line) ∧
    (locations c.cpu).stack 720 = ⟨c.cpu.reg 2 - 2784#64,2784⟩ := by
  have b := c.resources.bounds
  exact ⟨c.pc,rfl,b.aligned.bank .state,rfl,b.aligned.bank .affine,rfl,b.aligned.scalar,rfl,b.aligned.bank .line,
    b.space.valid.disjoint .state .line (by decide),rfl⟩

example {base} (c : Caller base) : specification.stepBound c = 94553 := by
  change traceBound = 94553
  decide +kernel

example {base} (c : Caller base) (env : c.Environment) :
    c.cpu.mem.read8 (base + 330#64) = 0x00#8 ∧
    c.cpu.mem.read8 (base + 331#64) = 0x00#8 ∧
    (∀ i : BlsMiller.RISCV64.Image true, RAMWindow (i.addr c.cpu) (byteLength i.bytes + 2)) ∧
    ∀ p, (scope c.cpu).protected p → RAMWindow p 1 :=
  ⟨c.fetchSuffix 0 (by decide),c.fetchSuffix 1 (by decide),env.placement.code,env.placement.data⟩

example {base} (c : Caller base) (out : CPU) (ok : specification.result c out) :
    let expected := reference (readPoint c.cpu.mem (c.cpu.reg 10)) (readQ c.cpu.mem (c.cpu.reg 11)) (readP c.cpu.mem (c.cpu.reg 12))
    pointValue out.mem (c.cpu.reg 10) = expected.point ∧
    pointValue out.mem (c.cpu.reg 13) = expected.line ∧
    out.reg 10 = 0 ∧ out.pc = c.cpu.reg 1 ∧ out.reg 2 = c.cpu.reg 2 ∧
    (∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register) ∧
    (out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4) ∧
    ∀ p, (scope c.cpu).protected p → ¬(scope c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p :=
  ⟨ok.outcome.point,ok.outcome.line,ok.outcome.status,ok.outcome.link,ok.outcome.stack,
    ok.outcome.preserved,ok.outcome.platform,ok.frame⟩

example {base} (c : Caller base) (env : c.Environment) (es : List (List Access)) (out : CPU)
    (run : specification.scheduled c env es out) :
    (∃ final, SailRun env.schedule 0 env.machine c.cpu es final out ∧
      StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
    ∃ serial, BlsMiller.RISCV64.Path true c.cpu c.cpu es serial ∧ Outcome c.cpu serial ∧
      ∀ p, ¬(scope c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p := run

end RISCV64
end Crypto.BlsMillerAdd
