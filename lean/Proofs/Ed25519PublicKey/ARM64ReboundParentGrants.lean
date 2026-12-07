import Proofs.Ed25519PublicKey.ARM64ReboundExpandHash

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)
open Crypto.Baseline (Authority)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice_inside)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 8192 in
theorem ExpandSeedLayout.physicalGrants {root base s seed authority}
    (layout : ExpandSeedLayout root base s)
    (admitted : CallerEntry base s (seedDescriptor seed) 56 authority)
    (stackRead : ∀ p, (stackRegion root 1504).Contains p → s.mem.canRead p 1 = true)
    (stackWrite : ∀ p, (stackRegion root 1504).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (literals : ∀ i < 712, s.mem.canRead (base + 1640#64 + BitVec.ofNat 64 i) 1 = true) :
    PhysicalSeedGrants base s seed := by
  let stack := stackRegion root 1504
  let memory := callMemory base s 56
  have valid := stackRegion_valid root 1504 layout.stackSpace
  have input (p : Word) (h : memory.input.Contains p) : stack.Contains p :=
    regionSlice_inside stack 1056 56 valid (by change 1056 + 56 ≤ 1504; decide) p (layout.inputRegion ▸ h)
  have frame (p : Word) (h : memory.frame.Contains p) : stack.Contains p :=
    regionSlice_inside stack 0 1056 valid (by change 0 + 1056 ≤ 1504; decide) p (layout.frameRegion ▸ h)
  have output (p : Word) (h : memory.digest.Contains p) : stack.Contains p :=
    regionSlice_inside stack 1216 64 valid (by change 1216 + 64 ≤ 1504; decide) p (layout.outputRegion ▸ h)
  have readInput (p : Word) (h : memory.header.Contains p ∨ (memory.payload (seedDescriptor seed)).Contains p) :
      s.mem.canRead p 1 = true := by
    rcases h with header | bytes
    · exact stackRead p (input p (admitted.memory.header_inside header))
    · exact stackRead p (input p (admitted.memory.payload_inside bytes))
  refine ⟨⟨literals, fun p h _ => readInput p h⟩, ?_, ?_⟩
  · intro p h
    rcases h with header | bytes | scratch
    · exact readInput p (.inl header)
    · exact readInput p (.inr bytes)
    · exact stackRead p (frame p scratch)
  · intro p h
    rcases h with digest | scratch
    · exact stackWrite p (output p digest)
    · exact stackWrite p (frame p scratch)

theorem expand_physicalGrants {windows base root s seed authority}
    (entry : ExpandInvocationGeometry root s)
    (frame : SnapshotFrameGrant s) (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x1 0 24)
    (seedBytes : ∀ i : Fin 32, (expandPayloadEntry s).mem.read8
      ((expandPayloadEntry s).readReg64 .x1 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (pc : s.pc = base) (live : s.status = .Running) (image : (expandProgram windows base).CodeLoaded s.mem)
    (shaValid : (callMemory (hashBase windows base) (expandSHAEntry windows s) 56).image.Valid)
    (apart : (stackRegion root 1504).Disjoint (callMemory (hashBase windows base) (expandSHAEntry windows s) 56).image)
    (grants : ExpandSeedAuthority root (hashBase windows base) (expandSHAEntry windows s) authority)
    (shaImage : LinkedImage (hashBase windows base) (expandSHAEntry windows s).mem)
    (stackRead : ∀ p, (stackRegion root 1504).Contains p → s.mem.canRead p 1 = true)
    (stackWrite : ∀ p, (stackRegion root 1504).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (literals : ∀ i < 712, s.mem.canRead (hashBase windows base + 1640#64 + BitVec.ofNat 64 i) 1 = true) :
    PhysicalSeedGrants (hashBase windows base) (expandSHAEntry windows s) seed := by
  have replayed := expand_prefixFromEntry frame header payload pc live image
  have layout := shaLayout replayed entry shaValid apart
  have encoded := actualSeedDescriptor windows s seed header payload seedBytes
  have admitted := layout.admit grants encoded shaImage replayed.entry replayed.running
  obtain ⟨_, path⟩ := replayed.path
  exact ExpandSeedLayout.physicalGrants layout admitted (fun p h => path.keepsReadable p 1 (stackRead p h))
    (fun p h => by rw [path.keepsPermissions]; exact stackWrite p h)
    (fun i h => path.keepsReadable _ 1 (literals i h))

end Crypto.Ed25519.PublicKey.ARM64.Rebound
