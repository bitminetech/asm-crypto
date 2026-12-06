import Proofs.Ed25519PublicKey.RISCV64CallerPointDispatch
import Proofs.Ed25519PublicKey.RISCV64PointMulEntryAdmission
import Proofs.Ed25519PublicKey.RISCV64PointInitSail
import Proofs.Ed25519PublicKey.RISCV64BasePointPlacement

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedBasePoint neutral)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 8192 in
theorem publicKeyPointEntry_memory {s : CPU} {seed : Vector UInt8 32}
    (caller : CallerSHAInitialization s) (dispatch : CallerPointDispatch s seed)
    (literal : RAMWindow (s.pc + 6432#64) 128)
    (literalAligned : (s.pc + 6432#64).toNat % 8 = 0)
    (literalRead : ∀ i < 16, s.mem.canRead (s.pc + 6432#64 + wordOffset i) 8 = true) :
    PointMulEntryMemory (publicKeyMultiplyEntry s) := by
  let target := publicKeyMultiplyEntry s
  let frame := s.reg 2#5 - 1664#64
  have stack : reservedStack target 384 = frame + 864#64 := by
    rw [reservedStack, show target.reg 2#5 = _ from dispatch.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have alignment : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have h := caller.expand.entry.stackAligned
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show target.pc = _ from dispatch.pc]
    exact dispatch.text
  · rw [show target.pc = _ from dispatch.pc]
    exact forwardEven _ _ caller.expand.entry.pcEven (by decide)
  · rw [stack]
    exact caller.expand.entry.stackRAM.offset (k := 864) (size := 496) (by decide) (by decide)
  · rw [stack]
    exact aligned_add _ _ alignment (by decide)
  · intro i fit
    rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add]
    change target.mem.allPerm (fun p => p.w && !p.x) (frame + BitVec.ofNat 64 (864 + i)) 1 = true
    rw [allPerm_eq_of_perm dispatch.permissions]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro k small
    have zero : k = 0 := by omega
    subst k
    simpa using (allPerm_true_iff _ _ _ _).mp caller.expand.entry.stackWrite (864 + i) (by omega)
  · rw [show target.reg 12#5 = _ from dispatch.table]
    exact literal
  · rw [show target.reg 12#5 = _ from dispatch.table]
    exact literalAligned
  · intro i fit
    apply dispatch.readable
    rw [show target.reg 12#5 = _ from dispatch.table]
    exact literalRead i fit

theorem publicKeyPointEntry_native {s : CPU} {seed : Vector UInt8 32}
    (caller : CallerSHAInitialization s) (dispatch : CallerPointDispatch s seed)
    (literal : RAMWindow (s.pc + 6432#64) 128)
    (literalAligned : (s.pc + 6432#64).toNat % 8 = 0)
    (literalRead : ∀ i < 16, s.mem.canRead (s.pc + 6432#64 + wordOffset i) 8 = true) :
    NativePhase (publicKeyMultiplyEntry s) (pointMulEntry (publicKeyMultiplyEntry s)) :=
  pointMulEntry_sail _ (pointMulEntry_fromMemory (publicKeyPointEntry_memory caller dispatch literal literalAligned literalRead))

theorem publicKeyPointEntry_initial {s : CPU} {seed : Vector UInt8 32}
    (dispatch : CallerPointDispatch s seed) (expanded : PointCoreABI (publicKeyExpandEntry s) (publicKeyExpanded s))
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (loaded : pointAt s (s.pc + 6432#64) = linkedBasePoint) :
    let target := publicKeyMultiplyEntry s
    let actual := pointMulEntry target
    MulEntryView target actual ∧
      (pointAt actual (actual.reg 2#5 + 256#64)).point = basePoint := by
  let target := publicKeyMultiplyEntry s
  let actual := pointMulEntry target
  have snapshot := publicKey_snapshotPlacement s expanded geometry
  refine ⟨pointMulEntry_initial target snapshot, ?_⟩
  rw [show pointAt actual (actual.reg 2#5 + 256#64) = _ from pointMulEntry_basePoint target snapshot]
  exact publicKey_basePointPlacementFromPath s dispatch.path expanded geometry rights loaded

end Crypto.Ed25519.PublicKey.RISCV64
