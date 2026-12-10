import Proofs.BlsG1Uncompress.RISCVParserBranchCall
import Proofs.BlsFpFromBytes.RISCVStandardInvocation
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp6Mul.RISCV64 (view)

theorem parser_scope_view (base : Addr) (actual : CPU) :
    Crypto.BlsFpFromBytes.StandardRISCV64.scope base
      (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual) =
      Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual := by
  simp only [Crypto.BlsFpFromBytes.StandardRISCV64.scope,
    Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion, Crypto.BlsFpFromBytes.StandardRISCV64.outputRegion,
    Crypto.BlsFpFromBytes.StandardRISCV64.stackRegion, Crypto.BlsFp6Mul.RISCV64.view_register]

theorem parser_view_scoped (base : Addr) (actual : CPU) :
    let child := view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual
    Crypto.HMACSHA256.RISCV64.ScopedPermissions
      (Crypto.BlsFpFromBytes.StandardRISCV64.scope base child) child.mem := by
  dsimp only
  rw [parser_scope_view, Crypto.BlsFp6Mul.RISCV64.view_mem]
  exact Crypto.BlsFp6Mul.RISCV64.restricted_scope _ _

theorem parser_view_loaded (base : Addr) (actual : CPU)
    (image : Crypto.BlsFpFromBytes.StandardRISCV64.Image)
    (loaded : Crypto.Poly1305.RISCV64.loaded image.bytes (image.address base) actual) :
    Crypto.Poly1305.RISCV64.loaded image.bytes (image.address base)
      (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual) := by
  simpa only [Crypto.Poly1305.RISCV64.loaded, Crypto.BlsFp6Mul.RISCV64.view_mem,
    Crypto.BlsFp6Mul.RISCV64.restricted_read8] using loaded

theorem parser_view_executable (base : Addr) (actual : CPU)
    (image : Crypto.BlsFpFromBytes.StandardRISCV64.Image)
    (valid : (Crypto.BlsFpFromBytes.StandardRISCV64.imageRegion base image).Valid)
    (executable : actual.mem.canExec (image.address base) (Crypto.Keccak256.byteLength image.bytes + 2) = true) :
    (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual).mem.canExec
      (image.address base) (Crypto.Keccak256.byteLength image.bytes + 2) = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_exec]
  · exact executable
  · intro i hi
    exact Or.inl (Or.inl ⟨image, Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ hi⟩)

theorem parser_view_read (base : Addr) (actual : CPU) (p : Addr)
    (held : (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual).protected p)
    (grant : actual.mem.canRead p 1 = true) :
    (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual).mem.canRead p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

theorem parser_view_write (base : Addr) (actual : CPU) (p : Addr)
    (held : (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual).exclusive p)
    (grant : actual.mem.canWrite p 1 = true) :
    (view (Crypto.BlsFpFromBytes.StandardRISCV64.scope base actual) actual).mem.canWrite p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_write]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held


end Crypto.BlsG1Uncompress.RISCV64
