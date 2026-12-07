import Proofs.SHA512Final.RISCV64Marker
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalPadding

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedPhase forwardEven)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Blocks.RISCV64.Caller (FinalPadMemory finalZeroPad_fromMemory countMask padInstructions paddedState)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.SHA512OneShot.RISCV64 (paddingPrefix_effect ZeroPadPlacement)

structure PaddingEntry (base : Addr) (s : CPU) (input : Input) : Prop
    extends MarkerEntry base s input where
  bufferRAM : RAMWindow (s.reg 10#5 + 72#64) 128
  bufferWrite : s.mem.canWrite (s.reg 10#5 + 72#64) 128 = true

theorem byteCountMask (bytes : Addr) :
    bytes &&& 127#64 = BitVec.ofNat 64 (bytes.toNat % 128) := by
  have bv : BitVec.ofNat 64 bytes.toNat = bytes := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (congrArg (· &&& 127#64) bv).symm.trans (countMask bytes.toNat)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem padding_memory {base s input} (entry : PaddingEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    FinalPadMemory base (execute seedFinalPrefix (seedFinalizeEntered s)) (input.count.toNat % 128 + 1) := by
  let v := seedFinalizeEntered s
  let out := execute seedFinalPrefix v
  have geometry := markGeometry s
  have view := paddingPrefix_effect v input.count (marker_count entry.toMarkerEntry)
  have atPrefix : v.pc = base + 28#64 := geometry.1.trans (congrArg (· + 28#64) entry.pc)
  have pc : out.pc = base + 62#64 := by
    rw [show out.pc = _ from view.cursor, atPrefix, BitVec.add_assoc]
    rfl
  have even : out.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 62 entry.aligned (by decide)
  have buffer : out.reg 18#5 = s.reg 10#5 + 72#64 := view.buffer.trans (congrArg (· + 72#64) geometry.2.1)
  obtain ⟨_, native⟩ := marker_replays entry.toMarkerEntry scope permissions
  have text := (Classical.choice entry.text).native native
  have fit := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
  refine ⟨text, pc, even, Nat.succ_le_of_lt fit, ?_, view.limit, buffer.symm ▸ entry.bufferRAM, ?_⟩
  · rw [show out.reg 5#5 = _ from view.index, byteCountMask, BitVec.ofNat_add]
  · intro j within
    rw [buffer]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro k one
    have zero : k = 0 := by omega
    subst k
    simp only [BitVec.add_zero]
    rw [native.permissions]
    exact (allPerm_true_iff _ _ _ _).mp entry.bufferWrite j within

def marked (s : CPU) := execute seedFinalPrefix (seedFinalizeEntered s)

set_option maxRecDepth 16384 in
theorem padding_replays {base s input} (entry : PaddingEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (paddedState (seedFinalizeEntered s) input.count.toNat) := by
  let out := marked s
  let n := padInstructions input.count.toNat
  have count : 128 - (input.count.toNat % 128 + 1) = n := by unfold n padInstructions; omega
  have plan : ZeroPadPlacement n out := count ▸ finalZeroPad_fromMemory (padding_memory entry scope permissions)
  obtain ⟨head, first⟩ := marker_replays entry.toMarkerEntry scope permissions
  have loop : ScopedSeedPhase scope out (runSeedZeroPad out n) :=
    ScopedSeedPhase.loop n (runSeedZeroPad out) fun i => by
      have guard := padGuard_borrowed (scope := scope) (runSeedZeroPad out i.val) (plan.guard (Fin.castSucc i))
      rw [padGuard_state] at guard
      have body := padBody_borrowed (scope := scope) _ (plan.zero i)
      rw [padCycle_step] at body
      exact guard.trans body
  have stop := padGuard_borrowed (scope := scope) _ (plan.guard (Fin.last n))
  rw [padGuard_state] at stop
  obtain ⟨tail, next⟩ := BorrowedPhase.fromSeed (loop.trans stop) (permissions.preserved first.permissions)
  exact ⟨head ++ tail, first.append next⟩

end Crypto.SHA512Final.RISCV64
