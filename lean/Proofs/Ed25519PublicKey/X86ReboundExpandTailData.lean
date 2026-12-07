import Proofs.Ed25519PublicKey.X86ReboundSHAFrame

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (savedReg)
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.HMACSHA256.X86_64
  (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_word frame_saved_outside)
open Crypto.SHA512Blocks.X86_64.Caller (CallerEntry seedDescriptor)
open Crypto.ARM64.Imported (address_delta)

private theorem pushedLink (s : Cpu) :
    (pushedMemory s 6).readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [← frame_saved_memory .entry s]
  apply Mem.readN_congr
  intro j fit
  change j < 8 at fit
  apply frame_saved_outside
  have addr : s.regs.get .rsp + BitVec.ofNat 64 j =
      savedBase s + (48#64 + BitVec.ofNat 64 j) := by
    rw [savedBase, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [addr, address_delta, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem expandRestoreWords {s digest : Cpu}
    (stable : ∀ i : Fin 56, digest.mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 i.val)) :
    (digest.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)) ∧
    ∀ i : Fin 6, digest.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
  constructor
  · suffices hold : digest.mem.readSize .q (s.regs.get .rsp) =
        (pushedMemory s 6).readSize .q (s.regs.get .rsp) from hold.trans (pushedLink s)
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    have addr : savedBase s + BitVec.ofNat 64 (48 + j) = s.regs.get .rsp + BitVec.ofNat 64 j := by
      rw [savedBase, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [← addr]
    exact stable ⟨48 + j, by omega⟩
  · intro i
    rw [← frame_saved_word .entry s i, frame_saved_memory]
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stable ⟨savedOffset i + j, by unfold savedOffset; have bound := i.isLt; omega⟩

private theorem expandFrameGap (sp : Val) (j : Nat) (fit : j < 56) (k : Fin 32) :
    sp - 120#64 + 72#64 + BitVec.ofNat 64 j ≠ sp + 8#64 + BitVec.ofNat 64 k.val := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  intro equal
  have h := congrArg (fun a : Val => a - sp) equal
  dsimp only at h
  rw [BitVec.add_comm sp, BitVec.add_comm sp, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at h
  let i : Fin 56 := ⟨j, fit⟩
  exact (show ∀ i : Fin 56, ∀ m : Fin 32,
    -120#64 + (72#64 + BitVec.ofNat 64 i.val) ≠ 8#64 + BitVec.ofNat 64 m.val from by decide +kernel)
    i k h


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem reboundSuffixData {windows base auth s out seed}
    (prelude : ExpandPrefixPlacement windows (base + 1040#64) auth s)
    (memory : ExpandSeedSnapshot s)
    (sha : CallerEntry (imageBase windows base .sha512) (expandSHAEntry windows s) (seedDescriptor seed) 56 auth)
    (result : FramedSeed (expandSHAEntry windows s) seed sha out)
    (dest : s.regs.get .rdi = s.regs.get .rsp + 8#64)
    (privateFrame : ∀ i : Fin 56, ¬ (Crypto.SHA512Blocks.X86_64.Caller.callScope
      (imageBase windows base .sha512) (expandSHAEntry windows s) 56).exclusive
        (savedBase s + BitVec.ofNat 64 i.val)) :
    ExpandSuffixData out seed s (s.mem.readSize .q (s.regs.get .rsp)) := by
  let child := expandSHAEntry windows s
  have setup := expandHashEntry_data prelude memory
  have called := call_operands (expandCallSite s) (hashOffset windows - 89#64)
    prelude.call.live prelude.call.canonical
  have held : child.regs.get .rbx = s.regs.get .rdi := by
    exact called.2.2.2.1.trans (expandPrefix_destinationHeld s memory.live)
  have output : clampOutput out = s.regs.get .rdi :=
    (result.native.abi.saved ⟨0, by decide⟩).trans held
  have stack : out.regs.get .rsp = s.regs.get .rsp - 120#64 := by
    have h := result.native.abi.stack.trans (congrArg (fun p : Val => p + 8#64) setup.stack)
    change out.regs.get .rsp = s.regs.get .rsp - 128#64 + 8#64 at h
    rw [show s.regs.get .rsp - 128#64 + 8#64 = s.regs.get .rsp - 120#64 by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl] at h
    exact h
  have save : out.regs.get .rsp + 72#64 = savedBase s := by
    rw [stack, savedBase]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have stable (i : Fin 56) : out.mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (pushedMemory s 6).read (savedBase s + BitVec.ofNat 64 i.val) :=
    (result.frame _ (privateFrame i)).trans (expandHashEntry_keepsSavedFrame prelude memory.toExpandDescriptorRead i)
  have words := expandRestoreWords stable
  refine ⟨?_, stack, ?_, ?_, ?_⟩
  · intro j
    rw [output, ← setup.output]
    exact result.native.digest j
  · rw [save, savedBase, BitVec.sub_add_cancel]
    exact words.1
  · intro i
    rw [save]
    exact words.2 i
  · intro j fit k
    rw [stack, output, dest]
    exact expandFrameGap _ j fit k

end Crypto.Ed25519.PublicKey.X86_64.Rebound
