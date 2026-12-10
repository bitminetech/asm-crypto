import Proofs.BlsG1Mul.RISCVStandardAddWorkspace
import Proofs.BlsG1Mul.RISCVStandardDoubleWorkspace
import Proofs.BlsG1Mul.RISCVStandardLinked

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure ImageGrants (entry curr : CPU) : Prop where
  executable : ∀ r, curr.mem.canExec ((imagesAt entry).address r)
    (byteLength ((imagesAt entry).bytes r) + 2) = true
  even : ∀ r, ((imagesAt entry).address r).toNat % 2 = 0

theorem double_placement (entry child : CPU)
    (pc : child.pc = doubleBase entry.pc)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) child.mem)
    (grants : ImageGrants entry child) :
    Crypto.BlsG1Double.Standard.RISCV64.Placed child child := by
  constructor
  · intro r
    have h := loaded.bytes (.double r)
    have addr : r.addr child = (imagesAt entry).address (.double r) := by
      cases r <;> simp [imagesAt, Crypto.BlsG1Double.Standard.RISCV64.Image.addr, pc]
    rw [addr]
    exact h
  · intro r
    have h := grants.executable (.double r)
    have addr : r.addr child = (imagesAt entry).address (.double r) := by
      cases r <;> simp [imagesAt, Crypto.BlsG1Double.Standard.RISCV64.Image.addr, pc]
    rw [addr]
    exact h
  · intro r
    have h := grants.even (.double r)
    have addr : r.addr child = (imagesAt entry).address (.double r) := by
      cases r <;> simp [imagesAt, Crypto.BlsG1Double.Standard.RISCV64.Image.addr, pc]
    rw [addr]
    exact h

theorem add_placement (entry child : CPU)
    (pc : child.pc = addBase entry.pc)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) child.mem)
    (grants : ImageGrants entry child) :
    Crypto.BlsG1Add.Standard.RISCV64.Placed child child := by
  constructor
  · intro r
    have h := loaded.bytes (.add r)
    have addr : r.addr child = (imagesAt entry).address (.add r) := by
      cases r <;> simp [imagesAt, Crypto.BlsG1Add.Standard.RISCV64.Image.addr, pc]
    rw [addr]
    exact h
  · intro r
    have h := grants.executable (.add r)
    have addr : r.addr child = (imagesAt entry).address (.add r) := by
      cases r <;> simp [imagesAt, Crypto.BlsG1Add.Standard.RISCV64.Image.addr, pc]
    rw [addr]
    exact h
  · intro r
    have h := grants.even (.add r)
    have addr : r.addr child = (imagesAt entry).address (.add r) := by
      cases r <;> simp [imagesAt, Crypto.BlsG1Add.Standard.RISCV64.Image.addr, pc]
    rw [addr]
    exact h

#print axioms double_placement
#print axioms add_placement
end Crypto.BlsG1Mul.Standard.RISCV64
