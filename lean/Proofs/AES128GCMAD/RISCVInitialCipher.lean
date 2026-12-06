import Proofs.AES128GCMAD.RISCVInitialGeometry
import Proofs.AES128CTR.RISCV64EncryptReplay
import Proofs.AES128GCMAE.ARMByteLayout

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory)
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.AES128CTR (blockInWords blockInPlanes encryptWords_block)
open Crypto.AES128CTR.RISCV64 (CtrNativeRun readPlanesAt encrypt4Keys encrypt4Buffer encryptEvents executeEncrypt4
  encrypt4Budget encryptStackRegion encryptDataRegion encrypt4_access_of_regions encrypt_permissions_of_regions
  encrypt4_observed encrypt4_leaf_effect)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.Reference (aes128Expand)
open EthLib.Cryptography.Aes (cipher roundKey)

structure InitialCipherResult {base : Addr} (call : Invocation base) (entry out : CPU) : Prop where
  returns : out.pc = wrapperPC base 0xd2
  stack : out.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call out
  blocks : ∀ i : Fin 4, blockInWords (readPlanesAt out (wrapperStack call.cpu + 704#64)) i =
    cipher 10 (aes128Expand call.key) (blockInWords (readPlanesAt entry (wrapperStack call.cpu + 704#64)) i)
  frame : ∀ p, ¬(encryptStackRegion entry).Contains p → ¬(encryptDataRegion entry).Contains p →
    out.mem.cells p = entry.mem.cells p

attribute [local irreducible] executeEncrypt4 encryptEvents

set_option maxRecDepth 11000 in
theorem initial_encrypt4 {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (start : NativePath call call.cpu prior s) (ready : PlacedInitialCipher call s)
    (keys : ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (encrypt4Keys s r) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)) :
    let out := executeEncrypt4 s
    CtrNativeRun (aesBase base) s (encryptEvents s) out ∧ (encryptEvents s).length ≤ encrypt4Budget ∧
      InitialCipherResult call s out := by
  let out := executeEncrypt4 s
  obtain ⟨regions, apart⟩ := initial_cipher_geometry call start ready
  have access := encrypt4_access_of_regions (aesBase base) s ready.pc (aes_aligned call) apart
  have back : (s.reg 1#5).toNat % 2 = 0 := by
    rw [ready.link, wrapperPC]
    exact aligned_offset _ 0xd2 2 (by decide) call.aligned (by decide)
  obtain ⟨path, count⟩ := encrypt4_observed (aesBase base) s ready.pc (aes_aligned call) access
    (encrypt_permissions_of_regions s regions) (start.keeps_cipher call)
    (aes_fetch call (fun r => start.keeps_placement (call.cipherPlacement r)))
  obtain ⟨words, pc, stack, saved, frame⟩ := encrypt4_leaf_effect (aesBase base) s ready.pc (aes_aligned call) back access
  refine ⟨path, count, ⟨pc.trans ready.link, stack.trans ready.stack, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · exact (saved ⟨2, by decide⟩).trans ready.work.arguments.key
  · exact (saved ⟨3, by decide⟩).trans ready.work.arguments.nonce
  · exact (saved ⟨4, by decide⟩).trans ready.work.arguments.sealed
  · exact (saved ⟨5, by decide⟩).trans ready.work.arguments.associated
  · exact (saved ⟨6, by decide⟩).trans ready.work.arguments.output
  · exact (congrArg BitVec.toNat (saved ⟨7, by decide⟩)).trans ready.work.count
  · intro i
    have address : encrypt4Buffer s = wrapperStack call.cpu + 704#64 := ready.blocks
    rw [← address, words]
    exact encryptWords_block _ _ _ i (fun round => keys round i)
  · intro p offStack offData
    have stackValid := Crypto.HMACSHA256.stackRegion_valid _ 432 regions.available
    have outside := caller_outside_delta _ stackValid p offStack
    have baseEq : (encryptStackRegion s).base = savedBase s - 320#64 := by
      change s.reg 2#5 - 432#64 = s.reg 2#5 - 112#64 - 320#64
      rw [BitVec.sub_sub]
      rfl
    change 432 ≤ (p - (encryptStackRegion s).base).toNat at outside
    rw [baseEq] at outside
    exact frame p (caller_outside_delta _ regions.dataValid p offData) outside

end Crypto.AES128GCMAD.RISCV64
