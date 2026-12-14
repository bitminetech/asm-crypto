import Proofs.AES128GCMAD.X86InitialReplay
import Proofs.AES128CTR.X86EncryptGeometry
import Proofs.AES128CTR.X86EncryptPublicTrace

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack workspace_address callStack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR (blockInWords blockInPlanes encryptWords_block)
open Crypto.AES128CTR.X86_64 (encryptStackRegion encryptBufferRegion encryptScheduleRegion encrypt4WorkTop encrypt4Buffer
  Encrypt4Regions Encrypt4Layout encrypt_permissions_of_regions encrypt4_access_of_regions encrypt4_observed encrypt4_leaf_effect
  encrypt4Events executeEncrypt4 encrypt4Keys encryptReadPlanes encrypt4Budget Encrypt4Access)
open Crypto.Reference (aes128Expand)
open EthLib.Cryptography.Aes (cipher roundKey)

set_option maxRecDepth 10500 in
theorem initial_cipher_geometry {base : Val} (call : Invocation base) {before s : Cpu} (ready : FirstEncryptionReady call before s) :
    Encrypt4Regions call.authority s ∧ Encrypt4Layout (aesBase base) s := by
  have stack : encryptStackRegion s = regionSlice (callStack call.cpu) 240 424 := by
    rw [encryptStackRegion, encrypt4WorkTop, callerStack, ready.rsp, workspace_address]
    simp [regionSlice, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have data : encryptBufferRegion s = regionSlice (callStack call.cpu) 1368 64 := by
    rw [encryptBufferRegion, encrypt4Buffer, ready.blocks, workspace_address, BitVec.add_assoc]
    rfl
  have schedule : encryptScheduleRegion s = regionSlice (callStack call.cpu) 664 704 := by
    rw [encryptScheduleRegion, ready.schedule, workspace_address]
    rfl
  have work := stack_slot call 240 424 (by decide)
  have blocks := stack_slot call 1368 64 (by decide)
  have keys := stack_slot call 664 704 (by decide)
  have st (p : Val) (hit : (encryptStackRegion s).Contains p) : (callStack call.cpu).Contains p := work.2 p (stack ▸ hit)
  have buffer (p : Val) (hit : (encryptBufferRegion s).Contains p) : (callStack call.cpu).Contains p := blocks.2 p (data ▸ hit)
  have key (p : Val) (hit : (encryptScheduleRegion s).Contains p) : (callStack call.cpu).Contains p := keys.2 p (schedule ▸ hit)
  have rights : Encrypt4Regions call.authority s := ⟨stack ▸ work.1, data ▸ blocks.1, schedule ▸ keys.1,
    fun p h => call.stackAccess.read _ (st p h), fun p h => call.stackAccess.write _ (st p (Crypto.AES128CTR.X86_64.encrypt_scratch_inside s p h)),
    fun p h => call.stackAccess.read _ (buffer p h), fun p h => call.stackAccess.write _ (buffer p h),
    fun p h => call.stackAccess.read _ (key p h)⟩
  refine ⟨rights, ⟨rights.stackValid, rights.bufferValid, rights.scheduleValid, call.literalsAllowed.valid, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [stack, data]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 1368 + 64 ≤ 1536; decide)
  · rw [stack, schedule]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 664 + 704 ≤ 1536; decide)
  · intro p h
    exact call.separate p (.inl (st p h.1)) (.inr (.inr (.inr (.inr (.inr (.inl h.2))))))
  · rw [schedule, data]
    exact regionSlices_disjoint _ _ _ _ _ call.stackAccess.valid (by decide) (by change 1368 + 64 ≤ 1536; decide)
  · intro p h
    exact call.separate p (.inl (buffer p h.2)) (.inr (.inr (.inr (.inr (.inr (.inl h.1))))))

structure InitialCipherResult {base : Val} (call : Invocation base) (entry out : Cpu) : Prop where
  returns : out.rip = wrapperPC base 0x11d
  rsp : out.regs.get .rsp = wrapperStack call.cpu
  live : out.ms = none
  work : WorkRegisters call out
  blocks : ∀ i : Fin 4, blockInWords (encryptReadPlanes out (wrapperStack call.cpu + 704#64)) i =
    cipher 10 (aes128Expand call.key) (blockInWords (encryptReadPlanes entry (wrapperStack call.cpu + 704#64)) i)
  frame : ∀ p, ¬(encryptStackRegion entry).Contains p → ¬(encryptBufferRegion entry).Contains p → out.mem.read p = entry.mem.read p

attribute [local irreducible] executeEncrypt4 encrypt4Events

private theorem cipher_blocks {base : Val} (call : Invocation base) {before s out : Cpu}
    (ready : FirstEncryptionReady call before s)
    (words : encryptReadPlanes out (encrypt4Buffer s) =
      Crypto.AES128CTR.encryptWords (encrypt4Keys s) (encryptReadPlanes s (encrypt4Buffer s)))
    (keys : ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (encrypt4Keys s r) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega))
    (i : Fin 4) :
    blockInWords (encryptReadPlanes out (wrapperStack call.cpu + 704#64)) i =
      cipher 10 (aes128Expand call.key) (blockInWords (encryptReadPlanes s (wrapperStack call.cpu + 704#64)) i) := by
  have address : encrypt4Buffer s = wrapperStack call.cpu + 704#64 := ready.blocks
  rw [← address, words]
  exact encryptWords_block _ _ _ i (fun round => keys round i)

private theorem initial_cipher_result {base : Val} (call : Invocation base) {before s : Cpu}
    (ready : FirstEncryptionReady call before s) (layout : Encrypt4Layout (aesBase base) s)
    (access : Encrypt4Access (aesBase base) s)
    (back : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (keys : ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (encrypt4Keys s r) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)) :
    InitialCipherResult call s (executeEncrypt4 s) := by
  have effect := encrypt4_leaf_effect (aesBase base) s ready.live ready.pc access back
  refine ⟨effect.2.2.1.trans ready.resume, ?_, effect.2.2.2.1, ready.work.saved effect.2.2.2.2.1,
    cipher_blocks call ready effect.1 keys, ?_⟩
  · exact effect.2.1.trans (by rw [ready.rsp, BitVec.sub_add_cancel])
  · intro p offStack offBlocks
    exact effect.2.2.2.2.2 p (caller_outside_delta _ layout.dataValid p offBlocks)
      ((show 416 ≤ 424 by decide).trans (caller_outside_delta _ layout.stackValid p offStack))

set_option maxRecDepth 10500 in
set_option maxHeartbeats 3000000 in
theorem initial_encrypt4 {base : Val} (call : Invocation base) {before s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (ready : FirstEncryptionReady call before s)
    (keys : ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (encrypt4Keys s r) b = roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)) :
    let out := executeEncrypt4 s
    LinkedReplay (family base) call.authority s (encrypt4Events s) out ∧ (encrypt4Events s).length ≤ encrypt4Budget ∧
      InitialCipherResult call s out := by
  let out := executeEncrypt4 s
  obtain ⟨regions, layout⟩ := initial_cipher_geometry call ready
  have loaded := call.images.kept call.imagesAllowed start
  have access := encrypt4_access_of_regions (aesBase base) s ready.live ready.pc layout call.aesSpan (literals_kept call start)
  have allowed := encrypt_permissions_of_regions (aesBase base) call.authority s regions call.literalsAllowed
  have back : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
    rw [ready.resume]
    exact (call.imagesAllowed .wrapper).code 0x11d (by decide +kernel) |>.1
  have observed := encrypt4_observed (aesBase base) call.authority s ready.live ready.pc access back allowed
    (cipher_images loaded) (cipher_rights call.imagesAllowed)
  exact ⟨cipher_path observed.1, observed.2, initial_cipher_result call ready layout access back keys⟩

end Crypto.AES128GCMAD.X86_64
