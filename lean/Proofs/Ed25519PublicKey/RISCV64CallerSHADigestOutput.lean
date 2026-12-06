import Proofs.Ed25519PublicKey.RISCV64SHADigestAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

set_option maxRecDepth 8192 in
theorem publicKeySHA_digestOutputAddress (s : CPU) (seed : Vector UInt8 32) (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    let final := seedWrapperFinalEntry (expandSeedHashEntry (publicKeyExpandEntry s))
    let opened := seedFinalizeEntered final
    ∀ input : SeedFinalizeInput opened seed,
      (seedCompressorEntry opened).reg 9#5 = (s.reg 2#5 - 1664#64) + 1360#64 := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let opened := seedFinalizeEntered (seedWrapperFinalEntry sha)
  change ∀ _ : SeedFinalizeInput opened seed, (seedCompressorEntry opened).reg 9#5 = _
  intro input
  have init := (seedWrapperInitialization_fromMemory sha (publicKeySHAInit_memory s seed call geometry rights bytes)).data
  have update := publicKeySHA_updateInputs s seed call geometry rights bytes
  have shape := seedWrapper_finalGeometry sha init update.1 update.2
  have view := expandHashEntry_effect _ seed (publicKeyExpand_seedInput s seed geometry bytes)
  have args := publicKeyExpand_callArgs s
  have prep := seedFinalPrepared_effect opened seed input.count input.copied
  have arrived := enterSeedCompressor_effect (seedFinalPrepared opened)
  rw [show (seedCompressorEntry opened).reg 9#5 = _ from arrived.preservedOutput, prep.output, shape.dest,
    show sha.reg 11#5 = _ from view.dest,
    show (expandSave (publicKeyExpandEntry s)).reg 10#5 = _ from enter_keeps expand 64 10#5 (by decide),
    show expand.reg 10#5 = _ from args.2.1, reservedStack]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem digestOffset (base a b c d : Addr) :
    base + a + b + c - (base + d) = a + b + c - d := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    base + a + b + c = (a + b + c) + base := by ac_rfl
    _ = ((a + b + c - d) + d) + base := by rw [BitVec.sub_add_cancel]
    _ = _ := by ac_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem publicKeySHA_digestMemory {s opened : CPU} (ready : CallerSHADigestReset s opened)
    (caller : PublicKeyEntryMemory s) (pcAligned : s.pc.toNat % 8 = 0)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true)
    (out : (seedCompressorEntry opened).reg 9#5 = (s.reg 2#5 - 1664#64) + 1360#64) :
    SHADigestMemory (s.pc - 2560#64) (seedDigestEntry opened) := by
  let digest := seedDigestEntry opened
  let frame := s.reg 2#5 - 1664#64
  have dst : digest.reg 9#5 = frame + 1360#64 := ready.output.trans out
  have even : digest.pc.toNat % 2 = 0 := by
    rw [show digest.pc = _ from ready.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    change (s.pc.toNat + 18446744073709549290) % 2 = 0
    omega
  have align : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have same := caller.stackAligned
    omega
  refine ⟨ready.text, ready.pc, even, ready.index, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hashSlot, ready.ctx, dst]
    change 64 ≤ (frame + 864#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (frame + 1360#64)).toNat
    rw [digestOffset]
    exact (show ∀ i : Fin 8, ∀ j : Fin 8,
      64 ≤ (864#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 1360#64).toNat by decide +kernel) i j
  · rw [ready.ctx]
    exact caller.stackRAM.offset (k := 864) (size := 64) (by decide) (by decide)
  · rw [dst]
    exact caller.stackRAM.offset (k := 1360) (size := 64) (by decide) (by decide)
  · rw [ready.ctx]
    exact aligned_add _ _ align (by decide)
  · intro i fit
    apply ready.readable
    apply shaReadFromBytes
    intro j small
    rw [ready.ctx, wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact stackRead _ (by omega)
  · intro j fit
    change digest.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm ready.permissions, dst]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro k inside
    have zero : k = 0 := by omega
    subst k
    simp only [BitVec.add_zero]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp caller.stackWrite _ (by omega)

end Crypto.Ed25519.PublicKey.RISCV64
