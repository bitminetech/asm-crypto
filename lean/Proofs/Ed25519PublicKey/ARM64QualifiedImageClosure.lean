import Proofs.Ed25519PublicKey.ARM64QualifiedComposition

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open PointEncode.ARM64 (encoderRegion powerRegion multiplyRegion freezeRegion exponentRegion)
open PointMul.ARM64 (doubleBase addBase)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem code_transport {prog : Program} {old new : Arm64.Memory}
    (loaded : prog.CodeLoaded old)
    (copies : ∀ i < prog.code.length, new.cells (prog.base + BitVec.ofNat 64 i) =
      old.cells (prog.base + BitVec.ofNat 64 i)) : prog.CodeLoaded new := by
  obtain ⟨aligned, fits, bytes⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨aligned, fits, fun i inside => ?_⟩
  have same := copies i inside
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, same]
  exact bytes i inside

private theorem transferWithin {profile base root out} {prog : Program} {r : Region}
    (same : SameShared profile base root out) (loaded : prog.CodeLoaded root.mem)
    (start : prog.base = r.base) (size : prog.code.length = r.bytes)
    (held : ∀ p, r.Contains p → (scope profile base root).shared p) :
    prog.CodeLoaded out.mem := by
  have fits := (codeLoaded_iff.mp loaded).2.1
  rw [start, size] at fits
  apply code_transport loaded
  intro i inside
  rw [start]
  exact same _ (held _ (caller_region_contains_offset _ fits i (size ▸ inside)))

private theorem bytesTransport {profile base root out} {r : Region}
    (same : SameShared profile base root out) (size : r.bytes = 32) (valid : r.Valid)
    (held : ∀ p, r.Contains p → (scope profile base root).shared p) :
    FePow.ARM64.fieldAt out r.base = FePow.ARM64.fieldAt root r.base := by
  apply FePow.ARM64.field_eq_of_cells
  intro i
  exact same _ (held _ (caller_region_contains_offset _ valid i.val (size.symm ▸ i.isLt)))

theorem wrapperTransport {profile base s t} (same : SameShared profile base s t)
    (loaded : (program base).CodeLoaded s.mem) : (program base).CodeLoaded t.mem := by
  apply transferWithin (r := entryRegion base) same loaded rfl
  · change (program 0#64).code.length = 112
    decide +kernel
  · exact fun _ => Or.inl

theorem MulImage.transport {profile base s t} (same : SameShared profile base s t)
    (loaded : MulImage base s) : MulImage base t := by
  have held (p : Word) (member : mulShared base p) : (scope profile base s).shared p :=
    .inr (.inr (.inr (.inr (.inr (.inl member)))))
  refine ⟨?_, loaded.basePointFits, ?_, ?_, loaded.doubleFits, loaded.doubleChildFits, ?_, ?_,
    loaded.addFits, loaded.addChildFits, loaded.coefficientFits, ?_⟩
  · exact transferWithin same loaded.wrapper (PointMul.ARM64.wrapperCode _).1
      (PointMul.ARM64.wrapperCode _).2 (fun p h => held p (.inl h))
  · exact transferWithin (r := PointDouble.ARM64.wrapperRegion (doubleBase (mulBase base))) same
      loaded.doubleText (PointDouble.ARM64.wrapperCode _).1 (PointDouble.ARM64.wrapperCode _).2
      (fun p h => held p (.inr (.inl (.inl h))))
  · intro op
    exact transferWithin same (loaded.doubleChild op) (PointDouble.ARM64.childrenCode _ op).1
      (PointDouble.ARM64.childrenCode _ op).2 (fun p h => held p (.inr (.inl (.inr ⟨op, h⟩))))
  · exact transferWithin (r := PointAdd.ARM64.wrapperRegion (addBase (mulBase base))) same
      loaded.addText (PointAdd.ARM64.wrapperCode _).1 (PointAdd.ARM64.wrapperCode _).2
      (fun p h => held p (.inr (.inr (.inl (.inl h)))))
  · intro op
    exact transferWithin same (loaded.addChild op) (PointAdd.ARM64.childrenCode _ op).1
      (PointAdd.ARM64.childrenCode _ op).2 (fun p h => held p (.inr (.inr (.inl (.inr ⟨op, h⟩)))))
  · intro i
    rw [read8_of_cell _ (same _ (held _ (.inr (.inr (.inr
      (caller_region_contains_offset _ loaded.coefficientFits i.val i.isLt))))))]
    exact loaded.coefficientLoaded i

theorem EncodeImage.transport {profile base s t} (same : SameShared profile base s t)
    (loaded : EncodeImage base s) : EncodeImage base t := by
  have held (p : Word) (member : encodeShared base p) : (scope profile base s).shared p :=
    .inr (.inr (.inr (.inr (.inr (.inr member)))))
  refine ⟨?_, ?_, ?_, ?_, loaded.encoderFits, loaded.powerFits, loaded.multiplierFits,
    loaded.freezeFits, loaded.exponentFits, ?_⟩
  · refine transferWithin (r := encoderRegion (encodeBase base)) same loaded.encoder rfl ?_
      (fun p h => held p (.inl h))
    change (PointEncode.ARM64.image 0#64).code.length = 168
    decide +kernel
  · refine transferWithin (r := powerRegion (encodeBase base)) same loaded.power rfl ?_
      (fun p h => held p (.inr (.inl h)))
    change (FePow.ARM64.powerProgram 0#64).code.length = 200
    decide +kernel
  · refine transferWithin (r := multiplyRegion (encodeBase base)) same loaded.multiplier rfl ?_
      (fun p h => held p (.inr (.inr (.inl h))))
    change (FeMul.ARM64.image 0#64).code.length = 608
    decide +kernel
  · refine transferWithin (r := freezeRegion (encodeBase base)) same loaded.freeze rfl ?_
      (fun p h => held p (.inr (.inr (.inr (.inl h)))))
    change (Freeze.ARM64.image 0#64).code.length = 124
    decide +kernel
  · exact (bytesTransport (r := exponentRegion (encodeBase base)) same rfl loaded.exponentFits
      (fun p h => held p (.inr (.inr (.inr (.inr h)))))).trans loaded.literal

private theorem read64OfView {profile base t} (p : Word) :
    (expandView profile base t).read64 p = t.mem.read64 p := by
  simp only [Arm64.Memory.read64]
  rfl

private theorem viewCode {profile base s t} {prog : Program}
    (loaded : prog.CodeLoaded s.mem) (same : SameShared profile base s t)
    (places : ∀ i < prog.code.length, let p := prog.base + BitVec.ofNat 64 i
      (expandMemory profile base t).text.Contains p ∨ (expandMemory profile base t).shaText.Contains p)
    (shared : ∀ i < prog.code.length, (scope profile base s).shared (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded (expandView profile base t) := by
  have tCode := code_transport loaded (fun i within => same _ (shared i within))
  obtain ⟨aligned, fit, values⟩ := codeLoaded_iff.mp tCode
  refine codeLoaded_iff.mpr ⟨aligned, fit, fun i within => ?_⟩
  let p := prog.base + BitVec.ofNat 64 i
  have flags : (expandMemory profile base t).policy p = some Perm.rx := by
    unfold Expand.Memory.policy
    rw [if_pos (places i within)]
  have content := (values i within).1
  refine ⟨content, (Expand.Memory.viewPerm (expandMemory profile base t) t.mem p).trans flags, ?_⟩
  change (expandView profile base t).isLazyFree p = false
  simp only [Crypto.SHA512OneShot.memoryView, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree, flags]
  rfl

theorem expandTransport {profile base s t} (layout : Layout profile base s)
    (same : SameShared profile base s t)
    (loaded : (Expand.ARM64.expandProgram profile (expandBase base)).CodeLoaded s.mem) :
    (Expand.ARM64.expandProgram profile (expandBase base)).CodeLoaded (expandView profile base t) := by
  have length : (Expand.ARM64.expandProgram profile (expandBase base)).code.length = 156 := by
    cases profile <;>
      change (Expand.ARM64.expandProgram _ 0#64).code.length = 156 <;> decide +kernel
  have text (i : Nat) (fits : i < (Expand.ARM64.expandProgram profile (expandBase base)).code.length) :
      (expandText base).Contains (expandBase base + BitVec.ofNat 64 i) := by
    apply caller_region_contains_offset _ layout.expandValid
    rw [length] at fits
    exact fits
  apply viewCode loaded same
  · exact fun i hi => .inl (text i hi)
  · exact fun i hi => .inr (.inr (.inr (.inl (text i hi))))

open Crypto.SHA512Blocks.ARM64.Caller (LinkedImage wrapper update final)
open Crypto.SHA512Block.ARM64 (seedInitProgram blockProgram)

abbrev hashBase (profile : Expand.ARM64.LinkProfile) (base : Word) :=
  Expand.ARM64.shaBase profile (expandBase base)

private theorem hashOffset {profile base s} (layout : Layout profile base s) {offset : Nat}
    (fits : offset < 2352) :
    (hashClosure profile base).Contains (hashBase profile base + BitVec.ofNat 64 offset) :=
  caller_region_contains_offset _ layout.hashValid _ fits

private theorem shaTextByte {profile base s} (layout : Layout profile base s) {offset : Nat}
    (fits : offset < 1640) (t : State) :
    (expandMemory profile base t).shaText.Contains (hashBase profile base + BitVec.ofNat 64 offset) := by
  have all := hashOffset layout (by omega : offset < 2352)
  have noWrap : (hashBase profile base).toNat + 2352 ≤ 2^64 := layout.hashValid
  have delta : (hashBase profile base + BitVec.ofNat 64 offset).toNat =
      (hashBase profile base).toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨all.1, by rw [delta]; change _ < (hashBase profile base).toNat + 1640; omega⟩

private theorem shaTextTransport {profile base s t} (layout : Layout profile base s)
    (same : SameShared profile base s t) {prog : Program} (loaded : prog.CodeLoaded s.mem)
    {off : Nat} (start : prog.base = hashBase profile base + BitVec.ofNat 64 off)
    (fits : off + prog.code.length ≤ 1640) : prog.CodeLoaded (expandView profile base t) := by
  apply viewCode loaded same
  · intro i hi
    rw [start, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inr (shaTextByte layout (by omega : off + i < 1640) t)
  · intro i hi
    rw [start, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inr (.inr (.inr (.inr (.inl (hashOffset layout (by omega : off + i < 2352))))))

private theorem shaLiteralTransport {profile base s t} (layout : Layout profile base s)
    (same : SameShared profile base s t) (offset : Nat) (fits : offset + 8 ≤ 2352) :
    (expandView profile base t).read64 (hashBase profile base + BitVec.ofNat 64 offset) =
      s.mem.read64 (hashBase profile base + BitVec.ofNat 64 offset) := by
  rw [read64OfView]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hit := hashOffset layout (by have := i.isLt; omega : offset + i.val < 2352)
  exact same _ (.inr (.inr (.inr (.inr (.inl hit)))))

theorem shaTransport {profile base s t} (layout : Layout profile base s)
    (same : SameShared profile base s t)
    (loaded : LinkedImage (hashBase profile base) s.mem) :
    LinkedImage (hashBase profile base) (expandView profile base t) := by
  let address := hashBase profile base
  refine ⟨shaTextTransport layout same loaded.wrapper (off := 0) (by simp [wrapper, Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt]) ?_,
    shaTextTransport layout same loaded.init (off := 112) rfl ?_,
    shaTextTransport layout same loaded.update (off := 160) rfl ?_,
    shaTextTransport layout same loaded.final (off := 464) rfl ?_,
    shaTextTransport layout same loaded.blocks (off := 704) rfl ?_,
    ?_, ?_, ?_⟩
  · change 0 + (wrapper 0#64).code.length ≤ 1640; decide +kernel
  · change 112 + (seedInitProgram 0#64).code.length ≤ 1640; decide +kernel
  · change 160 + (update 0#64).code.length ≤ 1640; decide +kernel
  · change 464 + (final 0#64).code.length ≤ 1640; decide +kernel
  · change 704 + (blockProgram 0#64).code.length ≤ 1640; decide +kernel
  · intro i
    rw [show address + 2280#64 + BitVec.ofNat 64 (8 * i.val) =
      address + BitVec.ofNat 64 (2280 + 8 * i.val) by rw [BitVec.add_assoc, BitVec.ofNat_add]]
    exact (shaLiteralTransport layout same _ (by have := i.isLt; omega)).trans
      (by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using loaded.initial i)
  · exact (shaLiteralTransport layout same 2344 (by decide)).trans loaded.singleBlock
  · intro i
    rw [show address + 1640#64 + BitVec.ofNat 64 (8 * i.val) =
      address + BitVec.ofNat 64 (1640 + 8 * i.val) by rw [BitVec.add_assoc, BitVec.ofNat_add]]
    exact (shaLiteralTransport layout same _ (by have := i.isLt; omega)).trans
      (by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using loaded.constants i)

structure Loaded (profile : Expand.ARM64.LinkProfile) (base : Word) (s : State) : Prop where
  wrapper : (program base).CodeLoaded s.mem
  expand : (Expand.ARM64.expandProgram profile (expandBase base)).CodeLoaded s.mem
  hash : LinkedImage (hashBase profile base) s.mem
  multiply : MulImage base s
  encode : EncodeImage base s
  literal : ∀ i : Fin 128, s.mem.read8 (base + 6160#64 + BitVec.ofNat 64 i.val) =
    basePointBytes[i.val].toBitVec

def Loaded.closure {profile base s} (loaded : Loaded profile base s) (layout : Layout profile base s) :
    Closure profile base s :=
  ⟨fun _ same => wrapperTransport same loaded.wrapper, fun _ same => expandTransport layout same loaded.expand,
    fun _ same => shaTransport layout same loaded.hash, fun _ same => loaded.multiply.transport same,
    fun _ same => loaded.encode.transport same, loaded.multiply.basePointFits, loaded.literal⟩

structure InitialCall (profile : Expand.ARM64.LinkProfile) (base : Word) where
  cpu : State
  seed : Vector UInt8 32
  entry : cpu.pc = base
  live : cpu.status = .Running
  layout : Layout profile base cpu
  code : Loaded profile base cpu
  seedValue : ∀ i : Fin 32, cpu.mem.read8 (cpu.readReg64 .x0 + BitVec.ofNat 64 i.val) =
    seed[i.val].toBitVec

def InitialCall.call {profile base} (c : InitialCall profile base) : Call profile base :=
  ⟨c.cpu, c.seed, c.entry, c.live, c.layout, c.code.closure c.layout, c.seedValue⟩

theorem physicalResult {profile base} (c : InitialCall profile base)
    (env : BorrowEnvironment (scope profile base c.cpu) (fun _ => True)) :
    ∃ out events, Scheduled env 0 c.cpu events out ∧ Result c.call out ∧ events.length ≤ bound ∧
      (∀ fpcr, Framed env 0 ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩) ∧
      (∀ e ∈ events, CallAccess (scope profile base c.cpu) (observedAccessEvent e)) := by
  obtain ⟨out, events, run, result, count, owned⟩ := composedResult c.call env
  exact ⟨out, events, run, result, count, run.withFPCR, owned⟩

theorem physicalRaceFree {profile base} (c : InitialCall profile base)
    (env : BorrowEnvironment (scope profile base c.cpu) (fun _ => True)) :
    ∃ out events, Scheduled env 0 c.cpu events out ∧ Result c.call out ∧
      ∀ e ∈ events, ∀ tick state, ¬DataRace (observedAccessEvent e) (env.event tick state) := by
  obtain ⟨out, events, run, result, _, _, owned⟩ := physicalResult c env
  exact ⟨out, events, run, result, fun e seen tick state =>
    borrow_accesses_race_free _ _ _ (owned e seen) (env.accesses tick state trivial)⟩

theorem physicalEffects {profile base} (c : InitialCall profile base)
    (env : BorrowEnvironment (scope profile base c.cpu) (fun _ => True)) :
    ∃ out events, Scheduled env 0 c.cpu events out ∧ Result c.call out ∧
      ∀ e ∈ events, (∀ p, ¬(observedAccessEvent e).releases p) ∧
        ∀ p, ¬(observedAccessEvent e).changesProtection p := by
  obtain ⟨out, events, run, result, _, _, owned⟩ := physicalResult c env
  exact ⟨out, events, run, result, fun e seen => (owned e seen).2.2⟩

end Crypto.Ed25519.PublicKey.ARM64.Qualified
