import Proofs.KzgVerifyImpl.Negative
import Proofs.KzgFrNeg.RISCV64Equal

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2700000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Neg

open Crypto.KzgFrNeg
open Crypto.KzgFrNeg.RISCV64
open Crypto.Baseline
open Crypto.X25519.Add (Word)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions SailTransfer within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (LeafGrants SameLeafAddresses loaded Replay ScheduledExecution Op decodeChunk)
open Crypto.Keccak256 (byteLength)
private theorem grants {base : Addr} (c : Invocation base) :
    LeafGrants leaf base c.cpu := by
  have left : c.cpu.mem.canRead (inputAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.inputExtent c.inputReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have result : c.cpu.mem.canWrite (resultAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.resultExtent c.writable 0 32 (by change 0 + 32 ≤ 32; decide)
  have executable : c.cpu.mem.canExec base 170 = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have aligned : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have extent : leaf.size = 170 := by decide +kernel
  refine ⟨aligned, by rw [extent]; exact executable, ?_, ?_, ?_, ?_⟩
  · exact left
  · exact c.inputAligned
  · exact c.resultAligned
  · exact result

private theorem pool_read {base : Addr} (c : Invocation base) :
    c.cpu.mem.canRead (base + BitVec.ofNat 64 riscvModulusOffset) 32 = true := by
  have read := caller_region_read c.cpu.mem (constantRegion base) c.constantExtent
    c.constantReadable 0 32 (show 0 + 32 ≤ 32 by decide)
  simpa only [constantRegion, BitVec.add_zero] using read

private theorem pool_aligned {base : Addr} (c : Invocation base) :
    (base + BitVec.ofNat 64 riscvModulusOffset).toNat % 8 = 0 := by
  have offset : (BitVec.ofNat 64 riscvModulusOffset).toNat % 8 = 0 := by decide +kernel
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64),
    Nat.add_mod, c.baseAligned, offset]


theorem completed {base : Addr} (c : Invocation base) :
    Negated c.cpu.mem (run c.cpu).mem (inputAddr c.cpu) (resultAddr c.cpu) ∧
    (run c.cpu).pc = c.cpu.reg 1#5 &&& ~~~(1#64) ∧
    ∀ r ∉ localClobbers, (run c.cpu).reg r = c.cpu.reg r := by
  have f := serial c.cpu (by rw [c.pc]; exact c.constantMatch) c.valid
    c.resultExtent (by rw [c.pc];exact c.constantExtent) (by rw [c.pc];exact c.separateConstant)
  exact ⟨Negated.of_write (w := answer c.cpu) c.resultExtent f.1 f.2.2.1,f.2.1,native_registers _⟩

theorem replay {base : Addr} (c : Invocation base) :
    ∃ a b d, Path base c.cpu a b d :=
  path c.cpu c.pc c.code (grants c) (pool_read c) (pool_aligned c)

#print axioms completed
#print axioms replay

end Crypto.Kzg.VerifyImpl.RISCV64.Neg
