import Proofs.Ed25519PublicKey.RISCV64PruneAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Reference.SHA512Block (hashSeed)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem publicKeyExpand_pruneMemory {s : CPU} {seed : Vector UInt8 32} (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (wrapped : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true) :
    ExpandInvocation (publicKeyExpandEntry s) seed ∧ Nonempty (ExpandPlacement (publicKeyExpandEntry s)) := by
  let expand := publicKeyExpandEntry s
  let sha := expandSeedHashEntry expand
  let ready := expandAfterHash expand
  let frame := s.reg 2#5 - 1664#64
  have setup := publicKeyExpandPrefix_fromCaller s call.expand
  have input := publicKeyExpand_seedInput s seed geometry bytes
  have view : ExpandHashEntryView (expandSave expand) sha seed := expandHashEntry_effect _ seed input
  have shaStack : sha.reg 2#5 = frame + 1184#64 :=
    view.stack.trans ((enter_stack expand 64).trans (expandEntry_frame s))
  have ctx : seedWrapperContext sha = frame + 864#64 := by
    unfold seedWrapperContext reservedStack
    rw [shaStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have expandOut : expand.reg 10#5 = frame + 1360#64 := by
    rw [show expand.reg 10#5 = _ from (publicKeyExpand_callArgs s).2.1, reservedStack]
    simp only [frame, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have destination : sha.reg 11#5 = frame + 1360#64 :=
    view.dest.trans ((enter_keeps expand 64 10#5 (by decide)).trans expandOut)
  have link : sha.reg 1#5 = expand.pc + 78#64 := by
    rw [view.link, show (expandSave expand).pc = _ from (caller_enter_execution expand 64).2.1, BitVec.add_assoc]
    rfl
  have even : (sha.reg 1#5).toNat % 2 = 0 := by
    rw [link]
    exact forwardEven expand.pc 78 setup.aligned (by decide)
  have saved := seedWrapper_savedFromGeometry sha seed wrapped.input (by rw [destination, ctx, BitVec.add_assoc]; rfl) even
  have frameABI := seedWrapper_abi sha seed wrapped.input saved
  obtain ⟨_, trace⟩ := seedWrapper_borrowed (scope := publicKeyScope s) sha seed wrapped.input wrapped.placement
    (rights.preserved wrapped.startPermissions)
  have expandedText := expandPrefix_keepsText expand setup setup.text
  have text := expandedText.borrowed trace
  have output : ready.reg 8#5 = frame + 1360#64 :=
    (frameABI.2 ⟨1, by decide⟩).trans (view.savedDst.trans ((enter_keeps expand 64 10#5 (by decide)).trans expandOut))
  have stack : ready.reg 2#5 + 64#64 = frame + 1248#64 := by
    rw [show ready.reg 2#5 = _ from wrapped.result.2.2, shaStack, BitVec.add_assoc]
    rfl
  have aligned : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have same := call.expand.entry.stackAligned
    omega
  have perm (p : Addr) : ready.mem.perm p = s.mem.perm p :=
    (trace.permissions p).trans (wrapped.startPermissions p)
  have read (j : Nat) (fit : j < 1664) :
      ready.mem.canRead (frame + BitVec.ofNat 64 j) 1 = true := by
    apply SeedBorrowedTrace.keepsRead trace
    rw [show sha.mem = _ from congrArg CPU.mem (hashEntry_eq s)]
    exact (execute_grants _ s _ 1).2 (stackRead j fit)
  have write (j : Nat) (fit : j < 1664) :
      ready.mem.canWrite (frame + BitVec.ofNat 64 j) 1 = true := by
    change ready.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm perm]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro k small
    have zero : k = 0 := by omega
    subst k
    simpa using (allPerm_true_iff _ _ _ _).mp call.expand.entry.stackWrite j fit
  have prune : ExpandPruneMemory expand.pc ready := by
    refine ⟨text, frameABI.1.trans link, frameABI.1.symm ▸ even, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [output]
      exact call.expand.entry.stackRAM.offset (k := 1360) (size := 32) (by decide) (by decide)
    · rw [output]
      exact read 1360 (by decide)
    · rw [output, BitVec.add_assoc]
      exact read 1391 (by decide)
    · rw [output]
      exact write 1360 (by decide)
    · rw [output, BitVec.add_assoc]
      exact write 1391 (by decide)
    · rw [stack]
      exact call.expand.entry.stackRAM.offset (k := 1248) (size := 104) (by decide) (by decide)
    · rw [stack]
      exact aligned_add _ _ aligned (by decide)
    · intro j fit
      rw [stack, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact read _ (by omega)
  exact ⟨⟨input, wrapped.input, saved⟩, ⟨⟨expandSetup_fromCaller expand setup, wrapped.placement, ed25519Prune_fromMemory prune⟩⟩⟩

set_option maxRecDepth 8192 in
theorem publicKeyExpand_sailFromCaller {s : CPU} {seed : Vector UInt8 32} (call : CallerSHAInitialization s)
    (geometry : CallerGeometry .rvLinux s.pc (s.reg 2#5) (s.reg 10#5) (s.reg 11#5))
    (rights : ScopedPermissions (publicKeyScope s) s.mem)
    (bytes : ∀ j : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (wrapped : CallerSHAWrapper s (expandSeedHashEntry (publicKeyExpandEntry s)) seed)
    (stackRead : ∀ j < 1664, s.mem.canRead ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 j) 1 = true) :
    NativePhase (publicKeyExpandEntry s) (publicKeyExpanded s) ∧
      (∀ j : Fin 32, (publicKeyExpanded s).mem.read8 ((s.reg 2#5 - 1664#64) + 1360#64 + BitVec.ofNat 64 j.val) =
        (Crypto.Ed25519.PublicKey.prunedBytes (hashSeed seed))[j.val].toBitVec) := by
  obtain ⟨input, ⟨place⟩⟩ := publicKeyExpand_pruneMemory call geometry rights bytes wrapped stackRead
  have output : (publicKeyExpandEntry s).reg 10#5 = (s.reg 2#5 - 1664#64) + 1360#64 := by
    rw [(publicKeyExpand_callArgs s).2.1, reservedStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨expandExecution_sail _ seed input place, ?_⟩
  intro j
  rw [← output]
  exact expandReturned_scalar _ seed input j

end Crypto.Ed25519.PublicKey.RISCV64
