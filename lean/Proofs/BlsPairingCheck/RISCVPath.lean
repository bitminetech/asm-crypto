import Proofs.BlsPairingCheck.RISCVEmbed
import Proofs.BlsMillerLoop.RISCVPath
import Proofs.BlsFinalExponentiation.RISCVPath
import Proofs.BlsG1Affine.RISCVNative
import Proofs.BlsG2Affine.RISCVNative

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents nativeRights)
open Crypto.BlsPairingCheck.Image (riscvInstructions)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded)
open Crypto.Keccak256 (byteLength)

abbrev Trace := List (List Observation)

inductive Path (start : CPU) (sc : BorrowScope) : CPU → Trace → CPU → Prop where
  | nil (s : CPU) : Path start sc s [] s
  | wrapper {s t : CPU} {e}
      (perm : ScopedPermissions sc s.mem)
      (code : Loaded riscvInstructions start.pc s.mem)
      (exec : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true)
      (run : Replay riscvInstructions start.pc s e t) : Path start sc s (nativeEvents e) t
  | g1 {base : Addr} {c : BlsG1Affine.RISCV64.Invocation base} {s t : CPU} {e}
      (pc : c.cpu.pc = g1Base start.pc) (ambient : c.ambient = sc)
      (run : BlsG1Affine.RISCV64.Native c s e t) : Path start sc s (nativeEvents e) t
  | g2 {base : Addr} {c : BlsG2Affine.RISCV64.Invocation base} {s t : CPU} {e}
      (pc : c.cpu.pc = g2Base start.pc) (ambient : c.ambient = sc)
      (run : BlsG2Affine.RISCV64.Native c s e t) : Path start sc s (nativeEvents e) t
  | mul {base : Addr} {c : BlsFp12MulStandard.RISCV64.Invocation base} {s t : CPU} {e}
      (pc : c.cpu.pc = mulBase start.pc) (ambient : c.ambient = sc)
      (run : BlsFp12MulStandard.RISCV64.Native c s e t) : Path start sc s (nativeEvents e) t
  | miller {child s t : CPU} {e}
      (pc : child.pc = millerBase start.pc) (perm : ScopedPermissions sc s.mem)
      (mapped : BlsMillerLoop.RISCV64.Mapped child s)
      (run : BlsMillerLoop.RISCV64.Path child s e t) : Path start sc s (nativeEvents e) t
  | conj {child s t : CPU} {e}
      (pc : child.pc = conjBase start.pc) (perm : ScopedPermissions sc s.mem)
      (mapped : BlsFp12Conjugate.RISCV64.Placed child s)
      (run : BlsFp12Conjugate.RISCV64.Path child s e t) : Path start sc s (nativeEvents e) t
  | final {child s t : CPU} {e}
      (pc : child.pc = finalBase start.pc) (perm : ScopedPermissions sc s.mem)
      (run : BlsFinalExponentiation.RISCV64.Path child sc s e t) : Path start sc s e t
  | append {s mid t : CPU} {e f} (first : Path start sc s e mid) (last : Path start sc mid f t) :
      Path start sc s (e ++ f) t

variable {start s t : CPU} {sc : BorrowScope} {events : Trace}

theorem Path.rights (path : Path start sc s events t) :
    ∀ e ∈ events, ∀ o ∈ e, CallAccess sc o.event := by
  induction path with
  | nil => simp
  | wrapper perm _ _ run => exact nativeRights (run.borrowed_accesses perm)
  | g1 _ ambient run | g2 _ ambient run | mul _ ambient run => exact nativeRights (ambient ▸ run.borrowed)
  | miller _ perm _ run => exact nativeRights (run.borrowed perm)
  | conj _ perm _ run => exact nativeRights (run.borrowed_accesses perm)
  | final _ perm run => exact run.rights perm
  | append _ _ ih jh =>
    intro e he
    exact (List.mem_append.mp he).elim (ih e) (jh e)

#print axioms Path.rights

end Crypto.BlsPairingCheck.RISCV64
