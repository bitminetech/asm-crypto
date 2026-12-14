import Proofs.KzgCellChallenge.ARMAcceleratedHash

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.CellChallenge.ARM64.Accelerated

open Crypto.Baseline Crypto.ARM64.SHA
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_valid stackRegion_aligned
  frame_base_end regionSlice regionSlice_valid regionSlice_inside EncodedByteList)

-- Permissions are restricted to the outer call. Instruction fetch is tied to
-- the loaded 960-byte SHA2 program, including its constants.
def authority (scope : BorrowScope) (base : Address) : Authority where
  readable := scope.protected
  writable := scope.exclusive
  executable := (⟨base, 960⟩ : Region).Contains

structure Resources (outer : BorrowScope) (base sp data : Address) (s : Arm64.State)
    (args : Inputs) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  input : s.readReg64 .x0 = data
  output : s.readReg64 .x1 = (args.digest data).base
  stack : s.sp = sp - 96#64
  available : 512 ≤ sp.toNat
  aligned : sp.toNat % 16 = 0
  length : args.sha.bytes.size < 2^61
  workAligned : data.toNat % 8 = 0
  workValid : (args.work data).Valid
  textValid : (⟨base, 960⟩ : Region).Valid
  stackWork : (stackRegion sp 512).Disjoint (args.work data)
  stackText : (stackRegion sp 512).Disjoint (⟨base, 960⟩ : Region)
  workText : (args.work data).Disjoint (⟨base, 960⟩ : Region)
  code : (Crypto.ARM64.SHA.program base).CodeLoaded s.mem
  encoded : EncodedByteList s.mem data args.sha
  codeBorrow : ∀ p, (⟨base, 960⟩ : Region).Contains p → outer.shared p
  workBorrow : ∀ p, (args.work data).Contains p → outer.exclusive p
  stackBorrow : ∀ p, (stackRegion sp 512).Contains p → outer.exclusive p
  readable : ∀ p, outer.protected p → s.mem.canRead p 1 = true
  writable : ∀ p, outer.exclusive p → s.mem.canWrite p 1 = true

variable {outer : BorrowScope} {base sp data : Address} {s : Arm64.State}
  {args : Inputs}

theorem establish (r : Resources outer base sp data s args) :
    let m := callMemory base s (args.input 0).bytes
    CallerEntry base s args.sha (args.input 0).bytes (authority outer base) ∧
    (∀ p, m.scope.protected p → outer.protected p) ∧
    (∀ p, m.scope.exclusive p → outer.exclusive p) := by
  let m := callMemory base s (args.input 0).bytes
  have input : m.input = args.input data := by
    change (⟨s.readReg64 .x0, (args.input 0).bytes⟩ : Region) = _
    simp [r.input, Inputs.input, input, regionSlice, workspace]
  have output : m.digest = args.digest data :=
    congrArg (fun a : Address => (⟨a, 32⟩ : Region)) r.output
  have frame : m.frame = regionSlice (stackRegion sp 512) 288 128 := by
    change (⟨s.sp - 128#64, 128⟩ : Region) = _
    rw [r.stack, BitVec.sub_sub]
    exact (stackRegion_slice sp 512 288 128 (by decide)).symm
  have valid := stackRegion_valid sp 512 r.available
  have iSub (p : Address) (h : m.input.Contains p) : (args.work data).Contains p := by
    rw [input] at h
    exact input_inside r.workValid p h
  have oSub (p : Address) (h : m.digest.Contains p) : (args.work data).Contains p := by
    rw [output] at h
    exact digest_inside r.workValid p h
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
  have memory : m.Valid args.sha (authority outer base) := {
    layout := args.sha_layout
    sizeFits := args.extent_lt r.length
    extent := Nat.le_refl _
    inputValid := by rw [input]; exact input_valid r.workValid
    digestValid := by rw [output]; exact digest_valid r.workValid
    frameValid := by rw [frame]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 512; decide)
    imageValid := r.textValid
    inputAligned := by change (s.readReg64 .x0).toNat % 8 = 0; rw [r.input]; exact r.workAligned
    digestAligned := by
      change (s.readReg64 .x1).toNat % 8 = 0
      rw [r.output]
      change (data + BitVec.ofNat 64 (72 + 48 * args.commitments.size + 2112 * args.entries.size)).toNat % 8 = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := r.workAligned
      omega
    digestInput := by
      rw [input, output]
      exact fun p h => digest_separate r.workValid p ⟨h.2, h.1⟩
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
    length := r.length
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
    (args : Inputs) (events : List Event) : Prop where
  hash : Hash base s out args (authority outer base) events
  held : ∀ p, (callMemory base s (args.input 0).bytes).scope.protected p → outer.protected p
  owned : ∀ p, (callMemory base s (args.input 0).bytes).scope.exclusive p → outer.exclusive p
  digest : Crypto.Kzg.FrFromDigest.digestAt out.mem ((args.digest data).base) =
    (Crypto.Reference.sha256 args.sha).2
  platform : out.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
  result : out.readReg64 .x19 = s.readReg64 .x19
  work : out.readReg64 .x24 = s.readReg64 .x24
  link : out.readReg64 .lr = s.readReg64 .lr
  frame : ∀ p, ¬(nested sp).Contains p → ¬(args.digest data).Contains p →
    out.mem.cells p = s.mem.cells p
  saves : ∀ p, (regionSlice (stackRegion sp 512) 416 96).Contains p →
    out.mem.cells p = s.mem.cells p

theorem invoke (r : Resources outer base sp data s args) :
    ∃ out events, Returned outer base sp data s out args events := by
  obtain ⟨entry, held, owned⟩ := establish r
  obtain ⟨out, events, hash⟩ := execute entry
  let m := callMemory base s (args.input 0).bytes
  have stack := stackRegion_valid sp 512 r.available
  have stackFrame : m.frame = regionSlice (stackRegion sp 512) 288 128 := by
    change (⟨s.sp - 128#64, 128⟩ : Region) = _
    rw [r.stack, BitVec.sub_sub]
    exact (stackRegion_slice sp 512 288 128 (by decide)).symm
  have digest : m.digest = args.digest data :=
    congrArg (fun a : Address => (⟨a, 32⟩ : Region)) r.output
  have frame (p : Address) (noStack : ¬(nested sp).Contains p) (noDigest : ¬(args.digest data).Contains p) :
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
    congrFun hash.result.saved 1, congrFun hash.result.saved 6, congrFun hash.result.saved 12, frame, ?_⟩
  · rw [← r.output]
    exact hash.digest
  · intro p save
    apply frame
    · intro hit
      exact Crypto.HMACSHA256.regionSlices_disjoint _ 0 416 416 96 stack
        (by decide) (by change _ ≤ 512; decide) p ⟨hit, save⟩
    · intro hit
      exact r.stackWork p ⟨regionSlice_inside _ _ _ stack (by change _ ≤ 512; decide) p save,
        digest_inside r.workValid p hit⟩

#print axioms establish
#print axioms invoke

end Crypto.Kzg.CellChallenge.ARM64.Accelerated
