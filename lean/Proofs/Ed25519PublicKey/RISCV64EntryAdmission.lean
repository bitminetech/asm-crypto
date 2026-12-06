import Proofs.Ed25519PublicKey.RISCV64PublicKeySail
import Proofs.Ed25519PublicKey.RISCV64SegmentFromText
import Proofs.Poly1305.RISCV64MacStart

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

structure PublicKeyEntryMemory (s : CPU) : Prop where
  text : loaded publicKeyInstructions s.pc s
  textRAM : RAMWindow s.pc 96
  executable : s.mem.canExec s.pc 96 = true
  pcEven : s.pc.toNat % 2 = 0
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  stackRAM : RAMWindow (s.reg 2#5 - 1664#64) 1664
  stackWrite : s.mem.canWrite (s.reg 2#5 - 1664#64) 1664 = true

private theorem slotIndex (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) (present : slot ∈ frameSlots) :
    slot.index < 13 := by
  have checked : frameSlots.all (fun ss => decide (ss.index < 13)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked slot present)

private theorem saveAddress (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot) :
    reservedStack s 192 + savedOffset 192 slot =
      (s.reg 2#5 - 1664#64) + BitVec.ofNat 64 (1552 + 8 * slot.index) := by
  unfold reservedStack savedOffset
  rw [show BitVec.ofNat 64 (192 + 8 * slot.index) = 192#64 + BitVec.ofNat 64 (8 * slot.index) from BitVec.ofNat_add _ _,
    show BitVec.ofNat 64 (1552 + 8 * slot.index) = 1552#64 + BitVec.ofNat 64 (8 * slot.index) from BitVec.ofNat_add _ _,
    ← BitVec.add_assoc, ← BitVec.add_assoc]
  have offset : ∀ p : Addr, p - BitVec.ofNat 64 (192 + 112) + BitVec.ofNat 64 192 =
      p - 1664#64 + BitVec.ofNat 64 1552 := by
    intro p
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [offset]

private theorem permittedStack (s : CPU) (call : PublicKeyEntryMemory s)
    (a : Access) (present : a ∈ dataEvents publicKeySaveCode s) : a.permitted s.mem = true := by
  rw [publicKeySaveCode, caller_enter_data] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have bound := slotIndex slot member
  have alignment : (s.reg 2#5 - 1664#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub]
    have h := call.stackAligned
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 2 ^ 64 % 8 = 0
    omega
  have offsetAligned : (BitVec.ofNat 64 (1552 + 8 * slot.index)).toNat % 8 = 0 := by
    rw [BitVec.toNat_ofNat]
    omega
  have mapped : s.mem.canWrite ((s.reg 2#5 - 1664#64) + BitVec.ofNat 64 (1552 + 8 * slot.index)) 8 = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp call.stackWrite _ (by omega)
  rw [saveAddress]
  simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
  exact ⟨aligned_add _ _ alignment offsetAligned, mapped⟩

private theorem stackRAM (s : CPU) (call : PublicKeyEntryMemory s)
    (a : Access) (present : a ∈ dataEvents publicKeySaveCode s) : RAMWindow a.span.1 a.span.2 := by
  rw [publicKeySaveCode, caller_enter_data] at present
  obtain ⟨slot, member, rfl⟩ := List.mem_map.mp present
  have bound := slotIndex slot member
  change RAMWindow (reservedStack s 192 + savedOffset 192 slot) 8
  rw [saveAddress]
  exact call.stackRAM.offset (by omega) (by decide)

private theorem savePacked : ∀ parcel ∈ publicKeySaveImage, ChunkPacked parcel := by
  unfold ChunkPacked
  decide +kernel

set_option maxRecDepth 8192 in
theorem publicKeySave_fromEntry (s : CPU) (call : PublicKeyEntryMemory s) :
    SegmentAccess publicKeySaveImage publicKeySaveCode s (publicKeySaved s) := by
  have loadedText : loaded ([] ++ publicKeySaveImage ++ publicKeyInstructions.drop 14) s.pc s := by
    rw [List.nil_append, publicKeySaveImage, List.take_append_drop]
    exact call.text
  exact segmentFromLoadedText s.pc [] publicKeySaveImage (publicKeyInstructions.drop 14) publicKeySaveCode
    (by simp [byteLength]) call.pcEven loadedText 96 call.textRAM call.executable (by decide +kernel)
    savePacked (permittedStack s call) (stackRAM s call)

private theorem expandPacked : ∀ parcel ∈ publicKeyExpandImage, ChunkPacked parcel := by
  unfold ChunkPacked
  decide +kernel

private theorem prologuePc (s : CPU) : (publicKeySaved s).pc = s.pc + 28#64 :=
  (caller_enter_execution s 192).2.1

set_option maxRecDepth 8192 in
theorem publicKeyExpandCall_fromEntry (s : CPU) (call : PublicKeyEntryMemory s) :
    SegmentAccess publicKeyExpandImage publicKeyExpandCall (publicKeySaved s) (publicKeyExpandEntry s) := by
  let out := publicKeySaved s
  have codeGrants : CodeGrants publicKeyInstructions s.pc s := by
    refine ⟨call.pcEven, ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i inside
    exact (allPerm_true_iff _ _ _ _).mp call.executable _ (by
      have length : byteLength publicKeyInstructions ≤ 96 := by decide +kernel
      omega)
  have grants := data_grants_of_events publicKeySaveCode s (permittedStack s call)
  obtain ⟨_, before⟩ := fragment_replay
    (show checkFragment publicKeyInstructions 0 publicKeySaveCode = true by decide +kernel)
    (by simp : s.pc = s.pc + BitVec.ofNat 64 0) call.text codeGrants grants
  have retained : loaded publicKeyInstructions s.pc out := (before.keeps_code call.text codeGrants).1
  have split : publicKeyInstructions =
      publicKeyInstructions.take 14 ++ publicKeyExpandImage ++ publicKeyInstructions.drop 18 := by rfl
  have text : loaded (publicKeyInstructions.take 14 ++ publicKeyExpandImage ++ publicKeyInstructions.drop 18) s.pc out := by
    rw [← split]
    exact retained
  have exec : out.mem.canExec s.pc 96 = true := by
    change (execute publicKeySaveCode s).mem.canExec s.pc 96 = true
    unfold Arm64.Memory.canExec
    rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (execute_perm publicKeySaveCode s)]
    exact call.executable
  have aligned : out.pc.toNat % 2 = 0 := by
    rw [show out.pc = _ from prologuePc s, BitVec.toNat_add]
    have even := call.pcEven
    change (s.pc.toNat + 28) % 2^64 % 2 = 0
    omega
  have noData : ∀ a ∈ dataEvents publicKeyExpandCall out, False := by
    have empty : dataEvents publicKeyExpandCall out = [] := rfl
    rw [empty]
    simp
  exact segmentFromLoadedText s.pc (publicKeyInstructions.take 14) publicKeyExpandImage (publicKeyInstructions.drop 18)
    publicKeyExpandCall (prologuePc s) aligned text 96 call.textRAM exec (by decide +kernel) expandPacked
    (fun a h => (noData a h).elim) (fun a h => (noData a h).elim)

end Crypto.Ed25519.PublicKey.RISCV64
