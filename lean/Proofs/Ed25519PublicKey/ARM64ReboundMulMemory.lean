import Proofs.Ed25519PublicKey.ARM64ReboundMulLoop
import Proofs.Ed25519PublicKey.ARM64AddressGeometry
import Proofs.Ed25519PublicKey.ARM64MulResultGeometry

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Reference.SHA512Block (Word)

private theorem pointCalleeFrame {s entry : Arm64.State} (path : LinkedPath s entry)
    (stack : entry.sp = s.sp - 288#64) (available : 1504 ≤ s.sp.toNat)
    (aligned : s.sp &&& 15#64 = 0#64) (rights : PointStackGrants s.sp s) :
    Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant entry := by
  have savedSP : entry.sp - 96#64 = s.sp - 384#64 := by rw [stack, BitVec.sub_sub]; rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold Arm64.State.spAligned
    rw [stack]
    exact beq_iff_eq.mpr (subAligned s.sp 288 (by omega) (by decide) aligned)
  · rw [savedSP]
    exact subAligned s.sp 384 (by omega) (by decide) aligned
  · intro i
    obtain ⟨_, trace⟩ := path
    rw [savedSP, inStack s.sp 384 1120 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact trace.keepsWritable _ 8 ((rights _ (by have := i.isLt; omega)).2)

private theorem pointersReadable (s : Arm64.State) (p : Word) (bytes : Nat)
    (grant : s.mem.canRead p bytes = true) : (mulPointers s).mem.canRead p bytes = true := by
  exact decoded_keepsReadable mulPointerCode (mulSaved s) p bytes (by decide +kernel)
    (decoded_keepsReadable mulSave s p bytes (by decide +kernel) grant)

private theorem pointersWritable (s : Arm64.State) (p : Word) (bytes : Nat)
    (grant : s.mem.canWrite p bytes = true) : (mulPointers s).mem.canWrite p bytes = true := by
  exact decoded_keepsWritable mulPointerCode (mulSaved s) p bytes (by decide +kernel)
    (decoded_keepsWritable mulSave s p bytes (by decide +kernel) grant)

private theorem localPtrAsStack (sp : Word) :
    sp - 288#64 - 480#64 = sp - 1504#64 + 736#64 := by
  rw [BitVec.sub_sub, show 288#64 + 480#64 = 768#64 from rfl,
    show 1504#64 = 768#64 + 736#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem tableGrants {base : Word} {s entry : Arm64.State} (path : LinkedPath s entry)
    (mulSP : entry.sp = s.sp - 288#64)
    (baseSource : entry.readReg64 .x2 = base + 6160#64)
    (rights : PointStackGrants s.sp s)
    (readBase : ∀ (i k : Fin 4), s.mem.canRead
      (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true)
    (frame : Crypto.Ed25519.PublicKey.ARM64.SnapshotFrameGrant entry) :
    SnapshotSequenceGrant (mulPointers entry) .x2 256 ∧
      MulNeutralGrant entry := by
  have ptr := mulPointers_geometry entry frame
  have localPointer : (mulPointers entry).readReg64 .x15 =
      (s.sp - 1504#64) + 736#64 := by
    rw [ptr.1, show entry.sp = s.sp - 288#64 from mulSP]
    exact localPtrAsStack s.sp
  have source := ptr.2.1.trans baseSource
  obtain ⟨events, trace⟩ := path
  have copy : SnapshotSequenceGrant (mulPointers entry) .x2 256 := by
    apply snapshotSequence_grants _ _ _ (.inr rfl)
    · intro i k
      rw [snapshotSrc, source, show 32 * i.val = 0 + 32 * i.val by omega, copyOffset 0 i (by decide), Nat.zero_add]
      exact pointersReadable entry _ 8 (trace.keepsReadable _ 8 (readBase i k))
    · intro i k
      rw [snapshotDst, localPointer, copyOffset 256 i (by decide)]
      have grant := (rights
        (736 + (256 + 32 * i.val) + 8 * k.val) (by have := i.isLt; have := k.isLt; omega)).2
      rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at grant
      exact pointersWritable entry _ 8 (trace.keepsWritable _ 8 grant)
  refine ⟨copy, ?_⟩
  intro j
  have saved := mulBaseSaved_geometry entry frame copy
  have savedPointer : (mulBaseSaved entry).readReg64 .x15 =
      (s.sp - 1504#64) + 736#64 := by
    rw [saved.2.1, saved.1, show entry.sp = s.sp - 288#64 from mulSP]
    exact localPtrAsStack s.sp
  rw [savedPointer]
  have captured : snapshotPrefix (mulPointers entry) .x2 256 4 = mulBaseSaved entry :=
    snapshotPrefix_code _ _ _ _
  rw [← captured]
  apply snapshotKeepsWritable
  apply pointersWritable
  apply trace.keepsWritable
  have grant := (rights
    (736 + 8 * j.val) (by have := j.isLt; omega)).2
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at grant
  exact grant


structure RootPointAccess (base : Word) (s : Arm64.State) : Prop where
  space : 1504 ≤ s.sp.toNat
  aligned : s.sp &&& 15#64 = 0#64
  rights : PointStackGrants s.sp s
  scalar : ∀ i : Fin 32, s.mem.canRead (s.sp - 288#64 + BitVec.ofNat 64 i.val) 1 = true
  table : ∀ (i k : Fin 4), s.mem.canRead
    (base + 6160#64 + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 (8 * k.val)) 8 = true
  code : (pointMulProgram (base + 2384#64)).CodeLoaded s.mem
  double : LinkedPointFieldImages .doubling (base + 2384#64 + 1008#64) s
  add : LinkedPointFieldImages .addition (base + 2384#64 + 448#64) s
  coefficient : ∀ j : Fin 4, s.mem.canRead ((base + 2384#64 + 448#64) + 3096#64 + BitVec.ofNat 64 (j.val * 8)) 8 = true

theorem reboundPointMemory {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    (point : PointStart base s expanded seed) (mem : RootPointAccess base s) : RootPointMemory base s expanded := by
  have frame := pointCalleeFrame point.path point.stack mem.space mem.aligned mem.rights
  obtain ⟨copy, neutral⟩ := tableGrants point.path point.stack point.basePoint mem.rights mem.table frame
  exact ⟨mem.space, mem.aligned, ⟨frame, copy, neutral⟩, mem.rights, mem.scalar, mem.code,
    mem.double, mem.add, mem.coefficient⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
