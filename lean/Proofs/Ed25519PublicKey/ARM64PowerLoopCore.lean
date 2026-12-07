import Proofs.Ed25519PublicKey.ARM64PointResources
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrameCore
import Proofs.Ed25519PublicKey.ARM64PowerExecution

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Baseline (BorrowScope)
open Crypto.X25519.Invert (exponentWord)

structure PowerLoopText (base : Word) (s : Arm64.State) : Prop where
  code : (powerProgram base).CodeLoaded s.mem
  multiplication : (fieldProgram .mul (base + 320#64)).CodeLoaded s.mem

structure PowerLoopTable (table : Word) (s : Arm64.State) : Prop where
  read : ∀ i : Fin 4, s.mem.canRead (table + BitVec.ofNat 64 (8 * i.val)) 8 = true
  words : ∀ i : Fin 4, s.mem.read64 (table + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val

theorem PowerLoopTable.transport {scope : BorrowScope} {table : Word} {s t : Arm64.State}
    (code : PowerLoopTable table s) (permissions : ScopedPermissions scope s.mem)
    (outside : ∀ j : Fin 32, ¬scope.exclusive (table + BitVec.ofNat 64 j.val)) (path : LinkedPath s t) :
    PowerLoopTable table t := by
  obtain ⟨_, native⟩ := path
  refine ⟨fun i => native.keepsReadable _ _ (code.read i), ?_⟩
  intro i
  refine (read64_eq_of_cells (table + BitVec.ofNat 64 (8 * i.val)) (fun j => ?_)).trans (code.words i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact native.frame_outside_exclusive permissions _ (outside ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩)

structure PowerLoopCaller (root base table : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base + 72#64
  live : s.status = .Running
  stack : s.sp = root - 640#64
  stackFits : 1504 ≤ root.toNat
  stackAligned : root &&& 15#64 = 0#64
  text : PowerLoopText base s
  exponentPtr : s.readReg64 .x21 = table
  exponent : PowerLoopTable table s
  rights : PointStackGrants root s

end Crypto.Ed25519.PublicKey.ARM64
