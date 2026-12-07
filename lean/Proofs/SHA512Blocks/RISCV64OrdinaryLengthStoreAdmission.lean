import Proofs.SHA512Blocks.RISCV64OrdinaryLengthPrelude

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)

open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText forwardEven)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

structure OrdinaryLengthStoreByteMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText image base imageBytes s
  pc : s.pc = base + 144#64
  even : s.pc.toNat % 2 = 0
  hiRAM : RAMWindow (s.reg 28#5) 1
  loRAM : RAMWindow (s.reg 28#5 + 8#64) 1
  hiWrite : s.mem.canWrite (s.reg 28#5) 1 = true
  loWrite : s.mem.canWrite (s.reg 28#5 + 8#64) 1 = true

private theorem lengthWriteCore_eq :
    lengthWriteCore = [Crypto.SHA512Block.RISCV64.scalar (.store .byte 6 28 0#64) 4, Crypto.SHA512Block.RISCV64.scalar (.srli 6 6 8#6) 4,
      Crypto.SHA512Block.RISCV64.scalar (.store .byte 5 28 8#64) 4, Crypto.SHA512Block.RISCV64.scalar (.srli 5 5 8#6) 4,
      Crypto.SHA512Block.RISCV64.scalar (.addi 28 28 1#64) 2, Crypto.SHA512Block.RISCV64.scalar (.addi 7 7 (-1#64)) 2] := rfl

set_option maxRecDepth 8192 in
private theorem lengthWriteEvents (s : CPU) :
    dataEvents lengthWriteCore s = [.write (s.reg 28#5) .byte, .write (s.reg 28#5 + 8#64) .byte] := by
  simp (config := {decide := true}) [lengthWriteCore_eq, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.write, CPU.reg]

set_option maxRecDepth 8192 in
private theorem branchPC (s : CPU) : (lengthBranchReady s).pc = s.pc + 20#64 := by
  simp (config := {decide := true}) [lengthBranchReady, lengthWriteCore_eq, execute,
    Crypto.SHA512Block.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put,
    CPU.write, BitVec.add_assoc]

private theorem branchByte (i : Fin 4) :
    (image.flatMap Array.toList)[164 + i.val]! = lengthBranchParcel[i.val]! :=
  (show ∀ i : Fin 4, (image.flatMap Array.toList)[164 + i.val]! = lengthBranchParcel[i.val]! by decide +kernel) i

set_option maxRecDepth 8192 in
theorem ordinaryLengthStore_fromMemory {base : Addr} {s : CPU} (entry : OrdinaryLengthStoreByteMemory base s) :
    LengthStorePlacement s := by
  have split : image.take 50 ++ lengthWriteCoreImage ++ image.drop 56 = image := by decide +kernel
  have grant (a : Access) (h : a ∈ dataEvents lengthWriteCore s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [lengthWriteEvents] at h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one] using entry.hiWrite, entry.hiRAM⟩
    · exact ⟨by simpa [Access.permitted, Width.bytes, Nat.mod_one] using entry.loWrite, entry.loRAM⟩
  have body : Part lengthWriteCoreImage lengthWriteCore s :=
    segmentFromLoadedText base (image.take 50) lengthWriteCoreImage (image.drop 56) lengthWriteCore
      entry.pc entry.even (by rw [split]; exact entry.text.loaded) imageBytes entry.text.ram entry.text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grant a h).1) (fun a h => (grant a h).2)
  have after := entry.text.segment body (by decide +kernel) rfl
  let branch := lengthBranchReady s
  have addr : branch.pc = base + 164#64 := by
    rw [show branch.pc = _ from branchPC s, entry.pc, BitVec.add_assoc]
    rfl
  have even : branch.pc.toNat % 2 = 0 := by
    rw [show branch.pc = _ from branchPC s]
    exact forwardEven s.pc 20 entry.even (by decide)
  have fetch : FetchPlacement branch.mem branch.pc := by
    refine ⟨even, ?_, ?_⟩
    · rw [addr]
      exact after.ram.offset (k := 164) (size := 4) (by decide +kernel) (by decide)
    · rw [addr]
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j fit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have room : 168 ≤ imageBytes := by decide +kernel
      exact (allPerm_true_iff _ _ _ _).mp after.exec (164 + j) (by omega)
  refine ⟨body, even, fetch, ?_⟩
  intro j fit
  have small : j < 4 := by rw [lengthBranchParcel_exact] at fit; exact fit
  have bound : 164 + j < byteLength image := by
    have size : 168 ≤ byteLength image := by decide +kernel
    omega
  have value := after.loaded (164 + j) bound
  rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (congrArg UInt8.toBitVec value).trans (congrArg UInt8.toBitVec (branchByte ⟨j, small⟩))

end Crypto.SHA512Blocks.RISCV64.Caller
