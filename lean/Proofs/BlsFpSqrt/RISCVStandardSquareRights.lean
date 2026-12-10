import Proofs.BlsFpSqrt.RISCVStandardSquareMemory
namespace Crypto.BlsFpSqrt.RISCV64.Standard
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_read restricted_write)
open Crypto.BlsFpMul.RISCV64.StandardCall (leftRegion rightRegion resultRegion constantRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

private theorem byte_read {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.protected p) : (restrictMem scope m).canRead p 1 = m.canRead p 1 := by
  apply restricted_read
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using held
private theorem byte_write {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.exclusive p) : (restrictMem scope m).canWrite p 1 = m.canWrite p 1 := by
  apply restricted_write
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using held

theorem square_read {base : Addr} {c : Invocation base} {s : CPU} (pow : Powered c s)
    (p : Addr) (held : (squareScope base s).protected p) (source : c.cpu.mem.canRead p 1 = true) :
    (narrowedSquare base s).mem.canRead p 1 = true := by
  change (restrictMem (squareScope base s) (squareEntry base s).mem).canRead p 1 = true
  rw [byte_read held, (square_entry pow).mem]
  exact pow.read p 1 source

theorem square_write {base : Addr} {c : Invocation base} {s : CPU} (pow : Powered c s)
    (p : Addr) (held : (squareScope base s).exclusive p) (source : c.cpu.mem.canWrite p 1 = true) :
    (narrowedSquare base s).mem.canWrite p 1 = true := by
  change (restrictMem (squareScope base s) (squareEntry base s).mem).canWrite p 1 = true
  rw [byte_write held, (square_entry pow).mem]
  unfold Arm64.Memory.canWrite at *
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm pow.permission (fun cap => cap.w && !cap.x)]
  exact source

theorem square_alignment {base : Addr} (c : Invocation base) (k : Nat) (a : k % 8 = 0) :
    ((frame c.cpu).base + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have sp := c.stackAligned
  have fits := c.stackAvailable
  change (c.cpu.reg 2#5 - 1216#64 + BitVec.ofNat 64 k).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change (((2 ^ 64 - 1216 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 + k % 2 ^ 64) % 2 ^ 64) % 8 = 0
  omega
end Crypto.BlsFpSqrt.RISCV64.Standard
