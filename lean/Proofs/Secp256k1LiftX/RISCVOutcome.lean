import Proofs.Secp256k1LiftX.RISCVNative
import Proofs.Secp256k1LiftX.Agreement
import Proofs.HMACSHA256.BorrowedNative
import Proofs.Secp256k1LiftX.RISCVSail
import Proofs.HMACSHA256.RISCV64SailCall
namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay Scheduled)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions OwnedTiming PlacedSailTransfer within_scope frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

set_option maxRecDepth 19500
set_option maxHeartbeats 240000

def codeRegion (base : Addr) (r : Image) : Region :=
  ⟨(imagesAt base).address r, byteLength ((imagesAt base).bytes r) + 2⟩

def borrowScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := (∃ r : Image, (codeRegion base r).Contains p) ∨
    (inputBuffer s).Contains p ∨ (modulusTable base).Contains p ∨
    (sevenTable base).Contains p ∨ (exponentTable base).Contains p
  exclusive p := (stackBuffer s).Contains p ∨ (outputBuffer s).Contains p

structure Call (base : BitVec 64) where
  cpu : CPU
  invocation : Invocation base cpu
  codeExtent : ∀ r, (codeRegion base r).Valid
  separated : ∀ p, (borrowScope base cpu).exclusive p → ¬(borrowScope base cpu).shared p
  permissions : ScopedPermissions (borrowScope base cpu) cpu.mem

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (borrowScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (borrowScope base c.cpu) (event tick state)

theorem code_held {base : Addr} (c : Call base) (r : Image) (i : Nat)
    (inside : i < byteLength ((imagesAt base).bytes r) + 2) :
    (borrowScope base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨r, caller_region_contains_offset _ (c.codeExtent r) i inside⟩)


attribute [local irreducible] reference inputBytes pointBytes

theorem agrees.transfer {s : CPU} {x y : BitVec 64} {m n : Arm64.Memory}
    (before : agrees s x m) (status : y = x) (valid : (outputBuffer s).Valid)
    (cells : ∀ p, (outputBuffer s).Contains p → n.cells p = m.cells p) :
    agrees s y n := by
  unfold agrees at before ⊢
  simp only [status,pointBytes_eq valid rfl cells]
  exact before

attribute [local irreducible] agrees

structure Outcome {base : BitVec 64} (c : Call base) (out : CPU) : Prop where
  functional : agrees c.cpu (out.reg 10) out.mem
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  registers : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ p, (borrowScope base c.cpu).protected p → ¬(borrowScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

end Crypto.Secp256k1.LiftX.RISCV64
