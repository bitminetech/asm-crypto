import Proofs.BlsPairingCheck.RISCVInstall

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.RISCV64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.BlsMillerLoop.RISCV64 (Reads)
open Crypto.BlsMillerLoop.RISCV64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsMillerLoop.RISCV64 (Writes)

open Crypto.AES128CTR.RISCV64 (observations_append data_grants_append)

theorem Begin.can (h : Begin s sc) :
    (pushed s).mem.canRead (buffers s).pairs 8 = true := by
  have can : s.mem.canRead (buffers s).pairs 8 = true := by
    simpa [Layout.header] using caller_region_read _ _ h.access.frame.header
      (fun q hit => h.access.reads q (.inl ((buffers s).header_in q hit))) 0 8 (by change 0+8 ≤ 8;decide)
  rw [h.push.mem]
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ 13 _ _ can

theorem Begin.grants (h : Begin s sc) : DataGrants capture s := by
  have head := BlsMillerLoop.RISCV64.capture_grants h.writes
  rw [BlsMillerLoop.RISCV64.capture,Crypto.BlsFp12CyclotomicPow.RISCV64.data_append,
    Crypto.BlsFp12CyclotomicPow.RISCV64.data_append] at head
  change DataGrants (enter ++ install) s
  rw [data_grants_append]
  refine ⟨head.1.1,?_⟩
  let u := pushed s
  change DataGrants install u
  have ptr : u.reg 10 = (buffers s).pairs := (pushed_args h.push).1
  have can := h.can
  have grant : (Crypto.RISCV64.Access.read (u.reg 10 + 0#64) .double).permitted u.mem = true := by
    rw [ptr]
    simp [Crypto.RISCV64.Access.permitted,Width.bytes,h.access.frame.pairsAligned,show
      u.mem.canRead (buffers s).pairs 8 = true from can]
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,trivial⟩
  refine Bool.and_eq_true_iff.mpr ⟨?_,rfl⟩
  simp only [scalar_step,Instruction.step,CPU.advance,CPU.put]
  simpa (config := {decide := true}) [CPU.reg] using grant

def captured (s : Crypto.RISCV64.CPU) := installed (pushed s)
def captureEvents (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations capture s)

theorem capture_size (s : Crypto.RISCV64.CPU) : (captureEvents s).length = 20 := rfl

theorem Begin.installed (h : Begin s sc) :
    let t := captured s
    Preserved (pushed s) t ∧ t.pc = s.pc + 44#64 ∧
    memory t = memory (pushed s) ∧ Pointers (buffers s) 0 (buffers s).count 0 t := by
  obtain ⟨pairs,work,out⟩ := pushed_args h.push
  obtain ⟨fixed,pc,mem,ptrs⟩ := install_effect (l := buffers s) pairs work out
    (pushed_count h.push h.fits h.access.frame)
  refine ⟨fixed,?_,mem,ptrs⟩
  rw [captured,pc,h.push.pc,BitVec.add_assoc]
  rfl

#print axioms Begin.can
#print axioms Begin.grants
#print axioms capture_size
#print axioms Begin.installed

end Crypto.BlsPairingCheck.RISCV64
