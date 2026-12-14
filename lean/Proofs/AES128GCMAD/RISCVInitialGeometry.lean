import Proofs.AES128GCMAD.RISCVInitialCode
import Proofs.AES128GCMAD.RISCVPathResources
import Proofs.AES128CTR.RISCV64EncryptGeometry

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory)
open Crypto.Baseline
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (runDecoded encryptPC encrypt4Buffer Encrypt4Regions Encrypt4Separation
  encryptStackRegion encryptDataRegion encryptKeyRegion)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion)

structure PlacedInitialCipher {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  pc : s.pc = encryptPC (aesBase base) 0
  link : s.reg 1#5 = wrapperPC base 0xd2
  stack : s.reg 2#5 = wrapperStack call.cpu
  keys : s.reg 10#5 = wrapperStack call.cpu
  blocks : s.reg 11#5 = wrapperStack call.cpu + 704#64
  work : WorkRegisters call s

attribute [local irreducible] runDecoded

theorem place_initial_cipher {base : Addr} (call : Invocation base) {entry s : CPU} (expanded : ExpansionResult call entry s) :
    PlacedInitialCipher call (runDecoded initialArgs s) := by
  have placed := initial_arguments_effect s
  have stack : (runDecoded initialArgs s).reg 2#5 = wrapperStack call.cpu := placed.stack.trans expanded.stack
  refine ⟨?_, ?_, stack, placed.schedule.trans expanded.stack,
    placed.blocks.trans (congrArg (· + 704#64) expanded.stack), ?_⟩
  · rw [placed.pc, expanded.returns]
    simp [wrapperPC, encryptPC, aesBase, Crypto.AES128CTR.RISCV64.encrypt4Offset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [placed.link, expanded.returns, wrapper_pc_plus]
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> rw [placed.work _ (by decide)]
    exacts [expanded.work.arguments.key, expanded.work.arguments.nonce, expanded.work.arguments.sealed, expanded.work.arguments.associated, expanded.work.arguments.output, expanded.work.count]

theorem first_cipher_regions {base : Addr} (call : Invocation base) {s : CPU} (p : PlacedInitialCipher call s) :
    encryptStackRegion s = regionSlice (callStack call.cpu) 240 432 ∧
    encryptDataRegion s = regionSlice (callStack call.cpu) 1376 64 ∧
    encryptKeyRegion s = regionSlice (callStack call.cpu) 672 704 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [encryptStackRegion, stackRegion, p.stack, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [encryptDataRegion, encrypt4Buffer, p.blocks, workspace_address, BitVec.add_assoc]
    rfl
  · rw [encryptKeyRegion, p.keys, workspace_address]
    rfl

set_option maxRecDepth 11000 in
set_option maxHeartbeats 1500000 in
theorem initial_cipher_geometry {base : Addr} (call : Invocation base) {s : CPU} {events : List (List Access)}
    (incoming : NativePath call call.cpu events s) (placed : PlacedInitialCipher call s) :
    Encrypt4Regions (aesBase base) s ∧ Encrypt4Separation (aesBase base) s := by
  obtain ⟨stack, blocks, keys⟩ := first_cipher_regions call placed
  have st := stack_slot call 240 432 (by decide)
  have data := stack_slot call 1376 64 (by decide)
  have key := stack_slot call 672 704 (by decide)
  have available : 432 ≤ (s.reg 2#5).toNat := by
    rw [placed.stack, workspace_nat call]
    have := call.stackAvailable
    omega
  have aligned : (s.reg 2#5).toNat % 16 = 0 := placed.stack ▸ workspace_aligned call
  have keyAligned : (s.reg 10#5).toNat % 8 = 0 := by rw [placed.keys]; have := workspace_aligned call; omega
  have dataAligned : (encrypt4Buffer s).toNat % 8 = 0 := by
    rw [encrypt4Buffer, placed.blocks]
    exact aligned_offset _ 704 8 (by decide) (by have := workspace_aligned call; omega) (by decide)
  have read (r : Region) (inside : ∀ p, r.Contains p → (callStack call.cpu).Contains p) (p : Addr) (here : r.Contains p) :=
    incoming.keeps_read p (call.stackAccess.bytes p (inside p here))
  have write (r : Region) (inside : ∀ p, r.Contains p → (callStack call.cpu).Contains p) (p : Addr) (here : r.Contains p) :=
    incoming.keeps_write p (call.stackAccess.writes p (inside p here))
  have constant : Crypto.AES128CTR.RISCV64.constantRegion (aesBase base) = constantRegion (aesBase base) := by
    simp [Crypto.AES128CTR.RISCV64.constantRegion, constantRegion, Crypto.AES128CTR.RISCV64.literalAddress]
  refine ⟨⟨available, aligned, read _ (stack ▸ st.2), write _ (stack ▸ st.2), blocks ▸ data.1, dataAligned,
    read _ (blocks ▸ data.2), write _ (blocks ▸ data.2), keys ▸ key.1, keyAligned, read _ (keys ▸ key.2),
    Crypto.AES128CTR.RISCV64.bitslice_direction_permitted (aesBase base) s
      (constant ▸ call.constantAccess.valid) (constant ▸ call.constantAligned)
      (fun p h => incoming.keeps_read p (call.constantAccess.bytes p (constant ▸ h)))⟩, ?_⟩
  refine ⟨available, blocks ▸ data.1, keys ▸ key.1, ?_, ?_, ?_, constant ▸ call.constantAccess.valid, ?_, ?_, ?_⟩
  · rw [stack, blocks]
    exact regionSlices_disjoint _ 240 432 1376 64 call.stackAccess.valid (by decide) (by change 1376 + 64 ≤ 1600; decide)
  · rw [stack, keys]
    exact regionSlices_disjoint _ 240 432 672 704 call.stackAccess.valid (by decide) (by change 672 + 704 ≤ 1600; decide)
  · rw [keys, blocks]
    exact regionSlices_disjoint _ 672 704 1376 64 call.stackAccess.valid (by decide) (by change 1376 + 64 ≤ 1600; decide)

  · intro p both
    exact call.separate p (.inl (st.2 p (stack ▸ both.1)))
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (constant ▸ both.2))))))))
  · intro p both
    exact call.separate p (.inl (data.2 p (blocks ▸ both.1)))
      (.inr (.inr (.inr (.inr (.inr (.inr (.inl (constant ▸ both.2))))))))
  · exact ⟨fun i => (read8_of_cell _ (incoming.keeps_unwritable _ (call.constants.immutable i))).trans
      (call.constants.bytes i), fun i => by rw [incoming.keeps_permission]; exact call.constants.immutable i⟩

end Crypto.AES128GCMAD.RISCV64
