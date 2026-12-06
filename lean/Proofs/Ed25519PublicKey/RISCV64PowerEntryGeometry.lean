import Proofs.Ed25519PublicKey.RISCV64PowerRoundGeometry
import Proofs.Ed25519PublicKey.RISCV64PowerLoopPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Poly1305.RISCV64 (Op execute execute_keeps_register reservedStack savedBase)

private theorem snapshotStart_output (s : CPU) : (powerSnapshotStart s).reg 8#5 = s.reg 12#5 := by
  have original : (powerEntrySaved s).reg 12#5 = s.reg 12#5 := by
    unfold powerEntrySaved CPU.reg
    rw [(Crypto.Poly1305.RISCV64.caller_enter_execution s 64).1]
    change (s.put 2#5 (reservedStack s 64)).reg 12#5 = _
    simp (config := {decide := true}) [CPU.reg, CPU.put]
  have setup (u : CPU) : (execute powerEntryArgs u).reg 8#5 = u.reg 12#5 := by
    simp (config := {decide := true}) [powerEntryArgs, execute, Op.step, Crypto.SHA512Block.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      CPU.reg, CPU.put, CPU.advance]
  exact (setup _).trans original

private theorem powerEntered_dst (s : CPU) : (powerEntered s).reg 8#5 = s.reg 12#5 := by
  rw [powerEntryShape]
  exact (execute_keeps_register powerSetAccumulator _ 8#5 (by decide +kernel)).trans
    ((execute_keeps_register (snapshotCode 10#5 0 4) _ 8#5 (by decide +kernel)).trans
      (snapshotStart_output s))

private theorem powerComputedAtLoop (s : CPU) : powerComputed s = powerLoop (powerEntered s) 255 := rfl

attribute [local irreducible] powerComputed powerLoop powerEntered in
theorem powerComputed_layout (s : CPU) (aligned : s.pc.toNat % 2 = 0) :
    (powerComputed s).reg 8#5 = s.reg 12#5 ∧ (powerComputed s).reg 2#5 = reservedStack s 64 := by
  rw [powerComputedAtLoop]
  have rounds := powerEntered_roundGeometry s aligned
  exact ⟨(powerLoop_keeps (powerEntered s) 255 8#5 (.inl rfl) rounds).trans (powerEntered_dst s),
    (powerLoop_stack (powerEntered s) 255 rounds).trans (powerEntry_stack s)⟩

private theorem outputOutside : ∀ i : Fin 4, ∀ j : Fin 8,
    32 ≤ ((0#64 - (112#64 + 64#64)) + 32#64 + wordOffset i.val + BitVec.ofNat 64 j.val).toNat := by
  decide +kernel

private theorem frameOutside : ∀ i : Fin 13, ∀ j : Fin 8,
    32 ≤ ((0#64 - 112#64) + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val).toNat := by
  decide +kernel

private theorem callerDelta (s off : Addr) (a b : Addr) : s - off + a + b - s = 0#64 - off + a + b := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg 0#64, BitVec.zero_add]
  ac_rfl

set_option maxRecDepth 8192 in
theorem powerOutputAccess_fromCallerStack (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (output : s.reg 12#5 = s.reg 2#5) : PowerOutputAccess (powerComputed s) := by
  have layout := powerComputed_layout s aligned
  refine ⟨fun i j => ?_⟩
  rw [layout.1, output, layout.2, reservedStack, show BitVec.ofNat 64 (112 + 64) = 112#64 + 64#64 by decide]
  have delta : s.reg 2#5 - (112#64 + 64#64) + 32#64 + wordOffset i.val + BitVec.ofNat 64 j.val - s.reg 2#5 =
      (0#64 - (112#64 + 64#64)) + 32#64 + wordOffset i.val + BitVec.ofNat 64 j.val := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    simp only [BitVec.sub_eq_add_neg, BitVec.zero_add]
    ac_rfl
  rw [delta]
  exact outputOutside i j

set_option maxRecDepth 8192 in
theorem powerSavedCallerReturn_fromCallerStack (s : CPU) (aligned : s.pc.toNat % 2 = 0)
    (even : (s.reg 1#5).toNat % 2 = 0) (output : s.reg 12#5 = s.reg 2#5)
    (snapshot : ∀ i : Fin 4, ∀ j : Fin 8, 32 ≤
      ((powerSnapshotStart s).reg 10#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
        snapshotBase (powerSnapshotStart s) 0).toNat) : SavedCallerReturn s (powerCopied s) := by
  refine powerSavedCallerReturn s ⟨snapshot, powerOutputAccess_fromCallerStack s aligned output, ?_, even⟩
    (powerEntered_roundGeometry s aligned)
  intro i j
  rw [(powerComputed_layout s aligned).1, output, savedBase, callerDelta]
  exact frameOutside i j

end Crypto.Ed25519.PublicKey.RISCV64
