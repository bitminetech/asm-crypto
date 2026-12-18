import Proofs.BlsMiller.RISCVResources
import Proofs.BlsG2Double.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 19000

namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.AES128CTR.RISCV64 (DataGrants observations run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsG2Double.RISCV64 (aesOps loopEvents loop)

variable {k : Bool}

theorem fragment_path {initial s : CPU} {off : Nat} {ops : List Crypto.Poly1305.RISCV64.Op}
    (placed : Placed k initial s) (pc : s.pc = initial.pc + BitVec.ofNat 64 off)
    (checked : checkFragment (wrapper k) off (aesOps ops) = true)
    (grants : DataGrants (aesOps ops) s) :
    Path k initial s (observations (aesOps ops) s) (Crypto.Poly1305.RISCV64.execute ops s) := by
  have linked := Path.one placed Image.wrapperCode checked pc grants
  rw [show Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s = Crypto.Poly1305.RISCV64.execute ops s from run_core _ _] at linked
  exact linked

theorem loop_path {initial start : CPU} {off : Nat} {ops : List Crypto.Poly1305.RISCV64.Op}
    (placed : Placed k initial start) (checked : checkFragment (wrapper k) off (aesOps ops) = true)
    (n : Nat)
    (pc : ∀ i < n, (loop ops i start).pc = initial.pc+BitVec.ofNat 64 off)
    (grants : ∀ i < n, DataGrants (aesOps ops) (loop ops i start)) :
    Path k initial start (loopEvents ops start n) (loop ops n start) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have earlier := ih (fun i h => pc i (by omega)) (fun i h => grants i (by omega))
    exact earlier.append (fragment_path (earlier.keeps_placed placed) (pc n (by omega)) checked (grants n (by omega)))

#print axioms fragment_path
#print axioms loop_path

end Crypto.BlsMiller.RISCV64
