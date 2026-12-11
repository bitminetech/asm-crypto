import Proofs.SHA512Final.RISCV64Functional
import Proofs.SHA512Final.ReferencePadding

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Digest (lastPadBlock)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.SHA512OneShot (blockFromBytes frameOffset)
open Crypto.SHA512Blocks.RISCV64.Caller
open Crypto.SHA512Block.RISCV64 (seedFinalizeEntered)

private theorem state_gaps {base s input} (entry : DigestEntry base s input) (off : Nat)
    (fit : off < 200) :
    let p := s.reg 10#5 + BitVec.ofNat 64 off
    752 ≤ (p - (s.reg 2#5 - 864#64)).toNat ∧
      8 ≤ (p - (s.reg 2#5 - 112#64 + 104#64)).toNat ∧ 64 ≤ (p - s.reg 11#5).toNat := by
  let p := s.reg 10#5 + BitVec.ofNat 64 off
  have inside : (context s).Contains p := caller_region_contains_offset _ entry.contextValid off fit
  have work := caller_outside_delta (stackRegion s) entry.stackValid p
    (fun hit => entry.stateStack p ⟨inside, hit⟩)
  have slot : s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64 := by bv_omega
  refine ⟨(by decide : 752 ≤ 864).trans work, ?_, caller_outside_delta (digest s) entry.digestValid p
    (fun hit => entry.digestContext p ⟨hit, inside⟩)⟩
  rw [slot]
  exact frameOffset _ _ 856 864 8 (by decide) (by decide) work

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem final_count {base s input} (entry : DigestEntry base s input) (scope : BorrowScope)
    (rights : ScopedPermissions scope s.mem) :
    (done s input).mem.read64 (s.reg 10#5 + 64#64) = input.count := by
  have count := marker_count entry.toMarkerEntry
  rw [(markGeometry s).2.1] at count
  refine Eq.trans (congrArg (fun m : Arm64.Memory => m.read64 (s.reg 10#5 + 64#64)) (final_memory s input)) ?_
  refine Eq.trans ?_ count
  apply @read64_eq_of_cells (emitFinal (lastReturned (lengthReady s input))).mem (seedFinalizeEntered s).mem
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
  let p := s.reg 10#5 + BitVec.ofNat 64 (64 + j.val)
  have fit : 64 + j.val < 200 := by have := j.isLt; omega
  have safe := state_gaps entry _ fit
  have safeBody : BodyGap s p :=
    ⟨safe.1, safe.2.1, stateHashGap _ _ (by omega) fit, stateCountGap _ j, safe.2.2⟩
  have framed := @body_keeps_saved base s input entry scope rights p safeBody
  dsimp only [p] at framed ⊢
  with_reducible exact framed

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem final_buffer {base s input} (entry : DigestEntry base s input) (scope : BorrowScope)
    (rights : ScopedPermissions scope s.mem) (tail : TailLoaded s input) :
    blockFromBytes (done s input).mem (s.reg 10#5 + 72#64) = lastPadBlock (paddingWitness input) := by
  let core := lastEntry (lengthReady s input)
  have ptr : core.reg 11#5 = s.reg 10#5 + 72#64 := (last_dispatch entry.toBorrowEntry scope rights).site.data
  refine Eq.trans ?_ (last_octets entry.toBorrowEntry scope rights tail)
  rw [ptr]
  refine Eq.trans (congrArg (fun m : Arm64.Memory => blockFromBytes m (s.reg 10#5 + 72#64)) (final_memory s input)) ?_
  apply blockFromBytes_congr
  intro j fit
  apply @read8_of_cell (emitFinal (lastReturned (lengthReady s input))).mem core.mem
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
  let p := s.reg 10#5 + BitVec.ofNat 64 (72 + j)
  have within : 72 + j < 200 := by omega
  have safe := state_gaps entry _ within
  have digest := @digest_keeps_cell base s input entry scope rights p safe.2.2
  have block := @lastCompressorKeepsCell base s input entry.toBorrowEntry scope rights p safe.1
    (stateHashGap (s.reg 10#5) (72 + j) (by omega) within)
  have framed := digest.trans block
  dsimp only [p, core] at framed ⊢
  with_reducible exact framed

end Crypto.SHA512Final.RISCV64
