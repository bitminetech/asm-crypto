import Proofs.BlsFpPow.RISCVStandardLinked
import Proofs.BlsFpPow.RISCVStandardFragments

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Poly1305.RISCV64 (loaded Replay CodeGrants loaded_after_instruction)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

structure Images (base : Addr) (s : CPU) where
  wrapper : Code base s
  product : loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s
  wrapPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions base s.mem
  productPlacement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s.mem
  wrapperAligned : base.toNat % 2 = 0
  productAligned : (calleeBase base).toNat % 2 = 0

def Invocation.images {base : Addr} (c : Invocation base) : Images base c.cpu :=
  ⟨c.wrapper, c.product, c.wrapperPlacement, c.childPlacement, c.codeAligned, c.childAligned⟩

private theorem executable_prefix {s : CPU} {bytes : List (Array UInt8)} {base : Addr}
    (placement : ChunkCodePlacement bytes base s.mem) (aligned : base.toNat % 2 = 0) : CodeGrants bytes base s := by
  refine ⟨aligned, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i h
  exact (allPerm_true_iff _ _ _ _).mp placement.executable i (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

private theorem placement_perm {m n : Crypto.RISCV64.Memory} {bytes : List (Array UInt8)} {base : Addr}
    (initial : ChunkCodePlacement bytes base m) (perm : ∀ p, n.perm p = m.perm p) :
    ChunkCodePlacement bytes base n := by
  refine ⟨initial.window, ?_, initial.packed⟩
  rw [Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perm (·.x)]
  exact initial.executable

private theorem replay_other_code {sourceBytes : List (Array UInt8)} {location : Addr} {s t : CPU}
    {ops : List Crypto.Poly1305.RISCV64.Op} {events : List (List Access)}
    (path : Replay sourceBytes location s ops events t) {bytes : List (Array UInt8)} {base : Addr}
    (code : loaded bytes base s) (allowed : CodeGrants bytes base s) : loaded bytes base t := by
  induction path with
  | nil => exact code
  | @step cpu out op tail events _ grants _ ih =>
    exact ih (loaded_after_instruction code allowed grants) (allowed.keep op)

theorem Images.wrapper_run {base : Addr} {s t : CPU} {events : List (List Access)}
    (images : Images base s) (run : Serial base s events t) : Images base t := by
  refine ⟨run.keeps_own_code images.wrapper images.wrapPlacement, ?_,
    run.keeps_placement images.wrapPlacement, run.keeps_placement images.productPlacement,
    images.wrapperAligned, images.productAligned⟩
  apply run.keeps_code images.product
  intro i h
  exact (allPerm_true_iff _ _ _ _).mp images.productPlacement.executable i
    (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

theorem Images.product_run {base : Addr} {s t : CPU} {events : List (List Access)}
    (images : Images base s)
    (run : Replay Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) s Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode events t) :
    Images base t :=
  ⟨replay_other_code run images.wrapper (executable_prefix images.wrapPlacement images.wrapperAligned),
    replay_other_code run images.product (executable_prefix images.productPlacement images.productAligned),
    placement_perm images.wrapPlacement (Replay.keeps_perm run),
    placement_perm images.productPlacement (Replay.keeps_perm run), images.wrapperAligned, images.productAligned⟩

theorem Native.keep_images {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Native base s events t) (images : Images base s) : Images base t := by
  induction run with
  | done => exact images
  | wrapper chunk _ ih => exact ih (images.wrapper_run chunk)
  | product _ _ chunk _ ih => exact ih (images.product_run chunk)

end Crypto.BlsFpPow.RISCV64.Standard
