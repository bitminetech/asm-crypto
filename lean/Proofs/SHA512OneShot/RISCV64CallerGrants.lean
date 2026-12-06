import Proofs.SHA512OneShot.RISCV64Caller
import Proofs.SHA512Block.RISCV64SeedWrapperInitAdmission
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength logical_perm logicalPermission logical_read_one logical_write_one)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)

abbrev Invocation.memory {base : Addr} (call : Invocation base) :=
  callMemory base call.cpu call.extent

theorem Invocation.spanRAM {base : Addr} (call : Invocation base) (r : Region)
    (valid : r.Valid) (positive : 0 < r.bytes)
    (inScope : ∀ p, r.Contains p → call.memory.scope.protected p) : RAMWindow r.base r.bytes := by
  have first := call.borrowWindow r.base (inScope r.base ⟨by rfl, by omega⟩)
  let last := r.base + BitVec.ofNat 64 (r.bytes - 1)
  have lastRAM := call.borrowWindow last
    (inScope last (caller_region_contains_offset r valid _ (by omega)))
  have endFits : r.base.toNat + r.bytes ≤ 2^64 := valid
  have lastAddress : last.toNat = r.base.toNat + (r.bytes - 1) := by
    unfold last
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r.bytes - 1 < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have endRAM := lastRAM.2
  rw [lastAddress] at endRAM
  exact ⟨first.1, by omega⟩

theorem Invocation.spanWrite {base : Addr} (call : Invocation base) (r : Region) (valid : r.Valid)
    (exclusive : ∀ p, r.Contains p → call.memory.scope.exclusive p) :
    call.view.mem.canWrite r.base r.bytes = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i fit
  let p := r.base + BitVec.ofNat 64 i
  have write := logical_write_one (m := call.cpu.mem) call.caller.memory
    (exclusive p (caller_region_contains_offset r valid i fit))
  simpa using (allPerm_true_iff _ _ _ _).mp write 0 (by decide)

theorem Invocation.codeSlice {base : Addr} (call : Invocation base) (ops : List (Array UInt8))
    (off extent : Nat) (positive : 0 < extent) (fit : off + extent ≤ 2944)
    (length : byteLength ops ≤ extent)
    (bytes : loaded ops (base + BitVec.ofNat 64 off) call.cpu) :
    CallerText ops (base + BitVec.ofNat 64 off) extent call.view := by
  let text := regionSlice call.memory.image off extent
  have textValid := regionSlice_valid _ off extent call.caller.memory.imageValid fit
  refine ⟨bytes, call.imageWindow.offset fit positive, ?_, length⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  let p := text.base + BitVec.ofNat 64 i
  have image := regionSlice_inside _ _ _ call.caller.memory.imageValid fit p
    (caller_region_contains_offset text textValid i hi)
  change (call.view.mem.perm p).x = true
  rw [show call.view.mem.perm p = _ from logical_perm call.memory call.message call.cpu.mem p,
    logicalPermission, if_pos image]
  rfl

end Crypto.SHA512OneShot.RISCV64
