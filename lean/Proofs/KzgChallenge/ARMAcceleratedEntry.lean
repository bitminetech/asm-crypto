import Proofs.KzgChallenge.ARMAcceleratedHash

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.Challenge.ARM64.Accelerated

open Crypto.Baseline Crypto.ARM64.SHA
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_valid stackRegion_aligned
  frame_base_end regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open EthLib.Cryptography.Kzg (Blob Bytes48)

-- Permissions are restricted to the outer call. Instruction fetch is tied to
-- the loaded 960-byte SHA2 program, including its constants.
def authority (scope : BorrowScope) (base : Address) : Authority where
  readable := scope.protected
  writable := scope.exclusive
  executable := (⟨base, 960⟩ : Region).Contains

structure Resources (outer : BorrowScope) (base sp data : Address) (s : Arm64.State)
    (blob : Blob) (commitment : Bytes48) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  input : s.readReg64 .x0 = data
  output : s.readReg64 .x1 = data + 131200#64
  stack : s.sp = sp - 96#64
  available : 512 ≤ sp.toNat
  aligned : sp.toNat % 16 = 0
  workAligned : data.toNat % 8 = 0
  workValid : (workspace data).Valid
  textValid : (⟨base, 960⟩ : Region).Valid
  stackWork : (stackRegion sp 512).Disjoint (workspace data)
  stackText : (stackRegion sp 512).Disjoint (⟨base, 960⟩ : Region)
  workText : (workspace data).Disjoint (⟨base, 960⟩ : Region)
  code : (Crypto.ARM64.SHA.program base).CodeLoaded s.mem
  encoded : EncodedByteList s.mem data (message blob commitment)
  codeBorrow : ∀ p, (⟨base, 960⟩ : Region).Contains p → outer.shared p
  workBorrow : ∀ p, (workspace data).Contains p → outer.exclusive p
  stackBorrow : ∀ p, (stackRegion sp 512).Contains p → outer.exclusive p
  readable : ∀ p, outer.protected p → s.mem.canRead p 1 = true
  writable : ∀ p, outer.exclusive p → s.mem.canWrite p 1 = true

variable {outer : BorrowScope} {base sp data : Address} {s : Arm64.State}
  {blob : Blob} {commitment : Bytes48}

theorem establish (r : Resources outer base sp data s blob commitment) :
    let m := callMemory base s 131200
    CallerEntry base s (message blob commitment) 131200 (authority outer base) ∧
    (∀ p, m.scope.protected p → outer.protected p) ∧
    (∀ p, m.scope.exclusive p → outer.exclusive p) := by
  let m := callMemory base s 131200
  have input : m.input = hashInput data := by
    change (⟨s.readReg64 .x0, 131200⟩ : Region) = _
    simp [r.input, hashInput, regionSlice, workspace]
  have output : m.digest = hashOutput data :=
    congrArg (fun a : Address => (⟨a, 32⟩ : Region)) r.output
  have frame : m.frame = regionSlice (stackRegion sp 512) 288 128 := by
    change (⟨s.sp - 128#64, 128⟩ : Region) = _
    rw [r.stack, BitVec.sub_sub]
    exact (stackRegion_slice sp 512 288 128 (by decide)).symm
  have valid := stackRegion_valid sp 512 r.available
  have iSub (p : Address) (h : m.input.Contains p) : (workspace data).Contains p := by
    rw [input] at h
    exact regionSlice_inside _ _ _ r.workValid (by change _ ≤ 131232; decide) p h
  have oSub (p : Address) (h : m.digest.Contains p) : (workspace data).Contains p := by
    rw [output] at h
    exact regionSlice_inside _ _ _ r.workValid (by change _ ≤ 131232; decide) p h
  have fSub (p : Address) (h : m.frame.Contains p) : (stackRegion sp 512).Contains p := by
    rw [frame] at h
    exact regionSlice_inside _ _ _ valid (by change _ ≤ 512; decide) p h
  have stores : ∀ p, m.scope.exclusive p → outer.exclusive p := by
    rintro p (dest | saved)
    · exact r.workBorrow p (oSub p dest)
    · exact r.stackBorrow p (fSub p saved)
  have held : ∀ p, m.scope.protected p → outer.protected p := by
    rintro p ((src | text) | owned)
    · exact .inr (r.workBorrow p (iSub p src))
    · exact .inl (r.codeBorrow p text)
    · exact .inr (stores p owned)
  have memory : m.Valid (message blob commitment) (authority outer base) := {
    layout := message_well_formed _ _
    sizeFits := by change 131200 < 2^64; decide
    extent := by change 131200 ≤ 131200; decide
    inputValid := by rw [input]; exact regionSlice_valid _ _ _ r.workValid (by change _ ≤ 131232; decide)
    digestValid := by rw [output]; exact regionSlice_valid _ _ _ r.workValid (by change _ ≤ 131232; decide)
    frameValid := by rw [frame]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 512; decide)
    imageValid := r.textValid
    inputAligned := by change (s.readReg64 .x0).toNat % 8 = 0; rw [r.input]; exact r.workAligned
    digestAligned := by
      change (s.readReg64 .x1).toNat % 8 = 0
      rw [r.output, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
      change (data.toNat + 131200) % 8 = 0
      rw [Nat.add_mod, r.workAligned]
    digestInput := by
      rw [input, output]
      exact fun p h => hash_regions_disjoint _ r.workValid p ⟨h.2, h.1⟩
    digestFrame := fun p h => r.stackWork p ⟨fSub p h.2, oSub p h.1⟩
    digestImage := fun p h => r.workText p ⟨oSub p h.1, h.2⟩
    frameInput := fun p h => r.stackWork p ⟨fSub p h.1, iSub p h.2⟩
    frameImage := fun p h => r.stackText p ⟨fSub p h.1, h.2⟩
    inputRead := fun p h => held p (.inl (.inl h))
    frameRead := fun p h => held p (.inr (.inr h))
    imageRead := fun p h => held p (.inl (.inr h))
    frameWrite := fun p h => stores p (.inr h)
    digestWrite := fun p h => stores p (.inl h) }
  have room := r.available
  refine ⟨{
    memory := memory
    encoded := by rw [r.input]; exact r.encoded
    length := by rw [message_size]; decide
    stackAligned := by rw [r.stack]; exact stackRegion_aligned sp 96 r.aligned (by decide) (by omega)
    stackAvailable := by
      rw [r.stack]
      have e := frame_base_end sp 96 (by omega)
      change (sp - 96#64).toNat + 96 = sp.toNat at e
      omega
    loaded := r.code
    entry := r.pc
    running := r.running
    readValid := fun p _ granted => r.readable p granted
    writeValid := fun p _ granted => r.writable p granted
    execute := fun _ h => h }, held, stores⟩

-- The nested stack extends from the low end of the wrapper allocation
-- through the byte just below its 96-byte save area.
def nested (sp : Address) : Region := regionSlice (stackRegion sp 512) 0 416

structure Returned (outer : BorrowScope) (base sp data : Address) (s out : Arm64.State)
    (blob : Blob) (commitment : Bytes48) (events : List Event) : Prop where
  hash : Hash base s out blob commitment (authority outer base) events
  held : ∀ p, (callMemory base s 131200).scope.protected p → outer.protected p
  owned : ∀ p, (callMemory base s 131200).scope.exclusive p → outer.exclusive p
  digest : Crypto.Kzg.FrFromDigest.digestAt out.mem (data + 131200#64) =
    (Crypto.Reference.sha256 (message blob commitment)).2
  platform : out.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
  result : out.readReg64 .x19 = s.readReg64 .x19
  work : out.readReg64 .x22 = s.readReg64 .x22
  link : out.readReg64 .lr = s.readReg64 .lr
  frame : ∀ p, ¬(nested sp).Contains p → ¬(hashOutput data).Contains p →
    out.mem.cells p = s.mem.cells p
  saves : ∀ p, (regionSlice (stackRegion sp 512) 416 96).Contains p →
    out.mem.cells p = s.mem.cells p

theorem invoke (r : Resources outer base sp data s blob commitment) :
    ∃ out events, Returned outer base sp data s out blob commitment events := by
  obtain ⟨entry, held, owned⟩ := establish r
  obtain ⟨out, events, hash⟩ := execute entry
  let m := callMemory base s 131200
  have stack := stackRegion_valid sp 512 r.available
  have stackFrame : m.frame = regionSlice (stackRegion sp 512) 288 128 := by
    change (⟨s.sp - 128#64, 128⟩ : Region) = _
    rw [r.stack, BitVec.sub_sub]
    exact (stackRegion_slice sp 512 288 128 (by decide)).symm
  have digest : m.digest = hashOutput data :=
    congrArg (fun a : Address => (⟨a, 32⟩ : Region)) r.output
  have frame (p : Address) (noStack : ¬(nested sp).Contains p) (noDigest : ¬(hashOutput data).Contains p) :
      out.mem.cells p = s.mem.cells p := by
    apply hash.result.frame
    · apply Crypto.ARM64.Imported.caller_outside_delta m.frame entry.memory.frameValid
      rw [stackFrame]
      intro hit
      exact noStack (Crypto.HMACSHA256.regionSlice_subset _ 288 128 0 416 stack
        (by decide) (by decide) (by change _ ≤ 512; decide) p hit)
    · apply Crypto.ARM64.Imported.caller_outside_delta m.digest entry.memory.digestValid
      rw [digest]
      exact noDigest
  refine ⟨out, events, hash, held, owned, ?_, congrFun hash.result.saved 0,
    congrFun hash.result.saved 1, congrFun hash.result.saved 4, congrFun hash.result.saved 12, frame, ?_⟩
  · rw [← r.output]
    exact hash.digest
  · intro p save
    apply frame
    · intro hit
      exact Crypto.HMACSHA256.regionSlices_disjoint _ 0 416 416 96 stack
        (by decide) (by change _ ≤ 512; decide) p ⟨hit, save⟩
    · intro hit
      exact r.stackWork p ⟨regionSlice_inside _ _ _ stack (by change _ ≤ 512; decide) p save,
        regionSlice_inside _ _ _ r.workValid (by change _ ≤ 131232; decide) p hit⟩

#print axioms establish
#print axioms invoke

end Crypto.Kzg.Challenge.ARM64.Accelerated
