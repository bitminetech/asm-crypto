import Proofs.AES128CTR.RISCV64WrapperReplay
import Proofs.AES128CTR.RISCV64CtrGeometry
import Proofs.AES128CTR.RISCV64ExpandGeometry

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice frame_base_end regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_perm)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)

structure WrapperCallRegions (base : BitVec 64) (s : CPU) (inputExtent outputExtent : Nat) : Prop where
  entry : WrapperEntryRegions s inputExtent outputExtent
  expand : WrapperExpandRegions base s
  xor : WrapperXorRegions s inputExtent
  capacity : (wrapperOutputCapacity s).toNat ≤ outputExtent
  outputWrite : ∀ p, (wrapperOutputRegion s outputExtent).Contains p → s.mem.canWrite p 1 = true
  stackInput : (wrapperAllocation s).Disjoint (wrapperInputRegion s inputExtent)
  stackOutput : (wrapperAllocation s).Disjoint (wrapperOutputRegion s outputExtent)
  stackKey : (wrapperAllocation s).Disjoint (expandInputRegion s)
  stackCounter : (wrapperAllocation s).Disjoint (ctrCounterRegion s)
  stackConstants : (wrapperAllocation s).Disjoint (constantRegion base)
  outputConstants : (wrapperOutputRegion s outputExtent).Disjoint (constantRegion base)
  inputOutput : (wrapperInputRegion s inputExtent).Disjoint (wrapperOutputRegion s outputExtent)
  counterOutput : (ctrCounterRegion s).Disjoint (wrapperOutputRegion s outputExtent)

private theorem allocation_slice (s : CPU) (off len : Nat) (fit : off ≤ 1488) :
    regionSlice (wrapperAllocation s) off len = ⟨s.reg 2#5 - BitVec.ofNat 64 (1488 - off), len⟩ :=
  stackRegion_slice _ 1488 off len fit

private theorem wrapper_allocation_floor (s : CPU) :
    (wrapperAllocation s).base = wrapperStack s - 672#64 := by
  change s.reg 2#5 - 1488#64 = s.reg 2#5 - 816#64 - 672#64
  rw [BitVec.sub_sub]
  rfl

theorem allocation_outside_slice (s : CPU) (valid : (wrapperAllocation s).Valid)
    (p : BitVec 64) (off : ¬(wrapperAllocation s).Contains p) (start size : Nat) (fits : start + size ≤ 1488) :
    size ≤ (p - (regionSlice (wrapperAllocation s) start size).base).toNat :=
  caller_outside_delta _ (regionSlice_valid _ _ _ valid fits) p
    (fun h => off (regionSlice_inside _ _ _ valid fits p h))

theorem wrapper_saved_limit (s : CPU) (valid : (wrapperAllocation s).Valid) (p : BitVec 64)
    (off : ¬(wrapperAllocation s).Contains p) : 104 ≤ (p - savedBase s).toNat := by
  have h := allocation_outside_slice s valid p off 1376 104 (by decide)
  rw [allocation_slice _ 1376 _ (by decide)] at h
  exact h

theorem wrapper_work_limit (s : CPU) (valid : (wrapperAllocation s).Valid)
    (p : BitVec 64) (off : ¬(wrapperAllocation s).Contains p) :
    672 ≤ (p - (wrapperStack s - 672#64)).toNat := by
  have h := allocation_outside_slice s valid p off 0 672 (by decide)
  change 672 ≤ (p - ((wrapperAllocation s).base + 0#64)).toNat at h
  rw [BitVec.add_zero, wrapper_allocation_floor] at h
  exact h

theorem wrapper_table_base (s : CPU) :
    (regionSlice (wrapperAllocation s) 672 704).base = wrapperStack s :=
  congrArg Region.base (allocation_slice _ 672 704 (by decide))

private theorem wrapper_header_region_base (s : CPU) (extent : Nat) :
    (regionSlice (wrapperOutputRegion s extent) 8 16).base = wrapperHeaderBase s := rfl

private theorem wrapper_outside_io {base : BitVec 64} {s : CPU} {m n : Nat} (r : WrapperCallRegions base s m n)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (p : BitVec 64) (noStack : ¬(wrapperAllocation s).Contains p) (noOutput : ¬(wrapperOutputRegion s n).Contains p) :
    OutsideWrapperIO s p ∧ 104 ≤ (p - savedBase s).toNat := by
  have valid : (wrapperAllocation s).Valid := stackRegion_valid _ _ r.expand.available
  have slots := allocation_outside_slice s valid p noStack 672 704 (by decide)
  rw [wrapper_table_base] at slots
  have fits : 8 + 16 ≤ (wrapperOutputRegion s n).bytes := by have := r.capacity; change _ ≤ n; omega
  have header := caller_outside_delta (regionSlice (wrapperOutputRegion s n) 8 16)
    (regionSlice_valid _ _ _ r.entry.outputValid fits) p
    (fun h => noOutput (regionSlice_inside _ _ _ r.entry.outputValid fits p h))
  rw [wrapper_header_region_base] at header
  exact ⟨⟨slots, wrapper_work_limit s valid p noStack, header⟩, wrapper_saved_limit s valid p noStack⟩

attribute [local irreducible] wrapperGuard wrapperExpandEntry wrapperReady

set_option maxRecDepth 8192 in
private theorem wrapper_expand_access_of_regions (base : BitVec 64) (s : CPU)
    {m n : Nat} (r : WrapperCallRegions base s m n) (key : AES128Key)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (literals : CtrLiteralsLoaded base s.mem) : WrapperExpandAccess s := by
  let call := wrapperExpandEntry (wrapperGuard s)
  have header := wrapper_header_read_of_regions r.entry
  have ready := wrapper_expand_call_layout base s pc room header
  have valid : (wrapperAllocation s).Valid := stackRegion_valid _ _ r.expand.available
  have keySaved (i : Fin 16) : 104 ≤ (atByte (s.reg 10#5) i.val - savedBase s).toNat := by
    apply wrapper_saved_limit s valid
    intro hit
    exact r.stackKey _ ⟨hit, caller_region_contains_offset _ r.expand.keyValid i.val i.isLt⟩
  have stack : expandStackRegion call = regionSlice (wrapperAllocation s) 0 672 := by
    unfold expandStackRegion
    rw [show call.reg 2#5 = _ from ready.stack, allocation_slice _ 0 _ (by decide)]
    change (⟨s.reg 2#5 - 816#64 - 672#64, 672⟩ : Region) = ⟨s.reg 2#5 - 1488#64, 672⟩
    rw [BitVec.sub_sub]
    rfl
  have data : expandInputRegion call = expandInputRegion s := by unfold expandInputRegion; rw [show call.reg 10#5 = _ from ready.key]
  have slots : expandScheduleRegion call = regionSlice (wrapperAllocation s) 672 704 := by
    unfold expandScheduleRegion
    rw [show call.reg 11#5 = _ from ready.schedule, allocation_slice _ 672 _ (by decide)]
    rfl
  have readyLayout : ExpandLayout base call := by
    refine ⟨?_, by rw [data]; exact r.expand.keyValid, ?_, r.expand.constValid⟩
    · rw [show call.reg 2#5 = _ from ready.stack]
      have low : (wrapperStack s).toNat + 816 = (s.reg 2#5).toNat := frame_base_end _ _ r.entry.stackAvailable
      have := r.expand.available
      omega
    · rw [slots]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1488; decide)
  have stackInside := regionSlice_inside _ 0 672 valid (by change _ ≤ 1488; decide)
  have apart : ExpandSeparation base call := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [stack, data]; exact disjoint_subsets r.stackKey stackInside (fun _ h => h)
    · rw [stack, slots]; exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1488; decide)
    · rw [stack]; exact disjoint_subsets r.stackConstants stackInside (fun _ h => h)
    · rw [slots]; exact disjoint_subsets r.stackConstants
        (regionSlice_inside _ _ _ valid (by change _ ≤ 1488; decide)) (fun _ h => h)
  have table : CtrLiteralsLoaded base call.mem := by
    rw [show call.mem = _ from ready.memory]
    constructor
    · intro i
      have outside : ¬(wrapperAllocation s).Contains (literalAddress base i) :=
        fun h => r.stackConstants _ ⟨h, caller_region_contains_offset _ r.expand.constValid i.val i.isLt⟩
      have stable : (wrapperSavedMemory s).cells (literalAddress base i) = s.mem.cells (literalAddress base i) :=
        writeWords_outside _ _ _ 13 _ (wrapper_saved_limit s valid _ outside)
      exact (read8_of_cell _ stable).trans (literals.bytes i)
    · intro i
      unfold wrapperSavedMemory
      rw [writeWords_perm]
      exact literals.immutable i
  exact ⟨header, expand_access_of_regions base call key ready.pc aligned readyLayout apart table.literalBytes
    (wrapper_expand_key_bytes base s call key ready keySaved encoded), keySaved⟩

private theorem wrapper_io_access_of_regions {base : BitVec 64} {s : CPU} {m n : Nat}
    (r : WrapperCallRegions base s m n) (expand : WrapperExpandAccess s)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) : WrapperIOAccess s := by
  have valid : (wrapperAllocation s).Valid := stackRegion_valid _ _ r.expand.available
  have fits : 8 + 16 ≤ (wrapperOutputRegion s n).bytes := by have := r.capacity; change _ ≤ n; omega
  refine ⟨expand, ?_, ?_⟩
  · intro j
    let p := s.reg 12#5 + 8#64 + BitVec.ofNat 64 j.val
    have here : (wrapperInputRegion s m).Contains p := by
      dsimp only [p]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ r.entry.inputValid _ (by change 8 + j.val < m; have := j.isLt; have := r.entry.inputHeader; omega)
    exact wrapper_outside_io r room p (fun h => r.stackInput p ⟨h, here⟩) (fun h => r.inputOutput p ⟨here, h⟩)
  · intro i j k
    let table := regionSlice (wrapperAllocation s) 672 704
    have offset : 64 * i.val + 8 * j.val + k.val < table.bytes := by
      have := i.isLt
      have := j.isLt
      have := k.isLt
      change _ < 704
      omega
    have away := region_subrange_outside (regionSlice_valid _ _ _ valid (by change _ ≤ 1488; decide))
      r.entry.outputValid (disjoint_subsets r.stackOutput (regionSlice_inside _ _ _ valid (by change _ ≤ 1488; decide))
        (fun _ h => h)) _ 8 16 offset fits
    change 16 ≤ (table.base + BitVec.ofNat 64 (64 * i.val + 8 * j.val + k.val) -
      (regionSlice (wrapperOutputRegion s n) 8 16).base).toNat at away
    change 16 ≤ ((regionSlice (wrapperAllocation s) 672 704).base + _ - _).toNat at away
    rw [wrapper_table_base, wrapper_header_region_base] at away
    simpa only [wrapperScheduleSlot, mixLaneAddress, BitVec.ofNat_add, BitVec.add_assoc] using away

private theorem wrapper_source_inside {base : BitVec 64} {s : CPU} {m n : Nat}
    (r : WrapperCallRegions base s m n) (i : Nat) (fit : i < (wrapperInputCount s).toNat) :
    (wrapperInputRegion s m).Contains (atByte (wrapperSource s) i) := by
  let off := s.mem.read64 (s.reg 12#5 + 8#64)
  have bound := r.xor.inputPayload
  have inside := caller_region_contains_offset _ r.entry.inputValid (off.toNat + i)
    (by change off.toNat + i < m; change off.toNat + (wrapperInputCount s).toNat ≤ m at bound; omega)
  have addr : wrapperSource s = atByte (s.reg 12#5) off.toNat := by
    unfold wrapperSource atByte
    rw [show BitVec.ofNat 64 off.toNat = off from BitVec.ofNat_toNat 64 _, BitVec.add_comm]
  rw [addr, atByte_add]
  exact inside

set_option maxRecDepth 8192 in
private theorem helper_access_from_setup (base : BitVec 64) (s expanded call : CPU) (key : AES128Key)
    {m n : Nat} (r : WrapperCallRegions base s m n)
    (setup : WrapperReadyEffect base s expanded call key) (literals : CtrLiteralsLoaded base s.mem)
    (aligned : base.toNat % 2 = 0) (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) :
    CtrXorLeafAccess call (aes128Expand key) := by
  let stack := wrapperAllocation s
  let sourceOffset := (s.mem.read64 (s.reg 12#5 + 8#64)).toNat
  let size := (wrapperInputCount s).toNat
  have valid : stack.Valid := stackRegion_valid _ _ r.expand.available
  have work : ctrStackRegion call = regionSlice stack 64 608 := by
    unfold ctrStackRegion stack
    rw [setup.stack, allocation_slice _ 64 _ (by decide)]
    change (⟨s.reg 2#5 - 816#64 - 608#64, 608⟩ : Region) = ⟨s.reg 2#5 - 1424#64, 608⟩
    rw [BitVec.sub_sub]
    rfl
  have keys : ctrKeyRegion call = regionSlice stack 672 704 := by
    unfold ctrKeyRegion stack
    rw [setup.schedulePtr, allocation_slice _ 672 _ (by decide)]
    rfl
  have counter : ctrCounterRegion call = ctrCounterRegion s := by unfold ctrCounterRegion; rw [setup.counter]
  have source : ctrSourceRegion call = regionSlice (wrapperInputRegion s m) sourceOffset size := by
    unfold ctrSourceRegion regionSlice wrapperInputRegion
    rw [setup.count, setup.source, wrapperSource]
    change _ = (⟨s.reg 12#5 + BitVec.ofNat 64 sourceOffset, size⟩ : Region)
    rw [show BitVec.ofNat 64 sourceOffset = s.mem.read64 (s.reg 12#5 + 8#64) from BitVec.ofNat_toNat 64 _, BitVec.add_comm]
  have target : ctrTargetRegion call = regionSlice (wrapperOutputRegion s n) 24 size := by
    unfold ctrTargetRegion regionSlice wrapperOutputRegion
    rw [setup.count, setup.target, wrapperTarget]
  have fit : 24 + size ≤ n := Nat.le_trans room r.capacity
  have shape : CtrXorLayout call := by
    refine ⟨?_, ?_, by rw [counter]; exact r.xor.counterValid, ?_, ?_⟩
    · rw [setup.stack]
      have floor : (wrapperStack s).toNat + 816 = (s.reg 2#5).toNat := frame_base_end _ _ r.entry.stackAvailable
      have := r.expand.available
      omega
    · rw [keys]; exact regionSlice_valid _ _ _ valid (by change _ ≤ 1488; decide)
    · rw [source]; exact regionSlice_valid _ _ _ r.entry.inputValid r.xor.inputPayload
    · rw [target]; exact regionSlice_valid _ _ _ r.entry.outputValid fit
  have inWork := regionSlice_inside stack 64 608 valid (by change _ ≤ 1488; decide)
  have inKeys := regionSlice_inside stack 672 704 valid (by change _ ≤ 1488; decide)
  have inSource := regionSlice_inside (wrapperInputRegion s m) sourceOffset size r.entry.inputValid r.xor.inputPayload
  have inTarget := regionSlice_inside (wrapperOutputRegion s n) 24 size r.entry.outputValid fit
  have loaded : CtrLiteralsLoaded base call.mem := literals.transfer (fun i => by
    have here := caller_region_contains_offset _ r.expand.constValid i.val i.isLt
    obtain ⟨outside, saved⟩ := wrapper_outside_io r room _
      (fun h => r.stackConstants _ ⟨h, here⟩) (fun h => r.outputConstants _ ⟨h, here⟩)
    exact (setup.frame _ outside).trans (writeWords_outside _ _ _ 13 _ saved))
  have apart : CtrXorSeparation base call := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, r.expand.constValid, ?_, ?_, loaded⟩
    · rw [work, keys]; exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change _ ≤ 1488; decide)
    · rw [work, counter]; exact disjoint_subsets r.stackCounter inWork (fun _ h => h)
    · rw [work, source]; exact disjoint_subsets r.stackInput inWork inSource
    · rw [work, target]; exact disjoint_subsets r.stackOutput inWork inTarget
    · rw [source, target]; exact disjoint_subsets r.inputOutput inSource inTarget
    · rw [keys, target]; exact disjoint_subsets r.stackOutput inKeys inTarget
    · rw [work]; exact disjoint_subsets r.stackConstants inWork (fun _ h => h)
    · rw [target]; exact disjoint_subsets r.outputConstants inTarget (fun _ h => h)
  have represented : CtrXorSchedule call (aes128Expand key) := by
    intro i b
    rw [setup.schedulePtr]
    change blockInPlanes (readPlanesAt call (wrapperScheduleSlot s i)) b = _
    rw [setup.schedule]
    exact schedulePlanes_block key i b
  exact ctr_xor_separation_of_regions base call (aes128Expand key) setup.pc aligned shape apart represented

set_option maxRecDepth 8192 in
theorem wrapper_success_access_of_regions (base : BitVec 64) (s : CPU) {m n : Nat}
    (r : WrapperCallRegions base s m n) (key : AES128Key) (pc : s.pc = wrapperPC base 0)
    (aligned : base.toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (literals : CtrLiteralsLoaded base s.mem) : WrapperSuccessAccess s key := by
  have expand := wrapper_expand_access_of_regions base s r key pc aligned room encoded literals
  have io := wrapper_io_access_of_regions r expand room
  have setup := wrapper_ready_effect base s key pc aligned room io encoded
  have helper := helper_access_from_setup base s (wrapperExpanded s) (wrapperReady s) key r setup literals aligned room
  have valid : (wrapperAllocation s).Valid := stackRegion_valid _ _ r.expand.available
  have used : 24 + (wrapperInputCount s).toNat ≤ n := room.trans r.capacity
  have headerFit : 8 + 16 ≤ (wrapperOutputRegion s n).bytes := by change _ ≤ n; omega
  have outputFit : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputRegion s n).bytes := used
  refine ⟨io, helper, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fit
    have here := wrapper_source_inside r i fit
    exact wrapper_outside_io r room _ (fun h => r.stackInput _ ⟨h, here⟩) (fun h => r.inputOutput _ ⟨here, h⟩)
  · intro i
    have here := caller_region_contains_offset _ r.xor.counterValid i.val i.isLt
    exact wrapper_outside_io r room _ (fun h => r.stackCounter _ ⟨h, here⟩) (fun h => r.counterOutput _ ⟨here, h⟩)
  · intro i j
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    have inside : (wrapperAllocation s).Contains p := by
      apply regionSlice_inside _ 1376 104 valid (by change _ ≤ 1488; decide)
      rw [allocation_slice _ 1376 _ (by decide)]
      dsimp only [p]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (show (⟨savedBase s, 104⟩ : Region).Valid from by
        rw [← (show regionSlice (wrapperAllocation s) 1376 104 = (⟨savedBase s, 104⟩ : Region) from
          allocation_slice s 1376 104 (by decide))]
        exact regionSlice_valid _ _ _ valid (by change _ ≤ 1488; decide))
        (8 * i.val + j.val) (by change _ < 104; have := i.isLt; have := j.isLt; omega)
    have away (off width : Nat) (fit : off + width ≤ (wrapperOutputRegion s n).bytes) :
        width ≤ (p - (regionSlice (wrapperOutputRegion s n) off width).base).toNat :=
      caller_outside_delta _ (regionSlice_valid _ _ _ r.entry.outputValid fit) p
        (fun h => r.stackOutput p ⟨inside, regionSlice_inside _ _ _ r.entry.outputValid fit p h⟩)
    exact ⟨away 8 16 headerFit, away 24 _ outputFit⟩
  · intro i
    have here := caller_region_contains_offset _ r.entry.outputValid i.val (by change i.val < n; have := i.isLt; omega)
    exact wrapper_work_limit s valid _ (fun h => r.stackOutput _ ⟨h, here⟩)
  · intro i
    have here := caller_region_contains_offset _ r.entry.outputValid i.val (by change i.val < n; have := i.isLt; omega)
    have away := allocation_outside_slice s valid _ (fun h => r.stackOutput _ ⟨h, here⟩) 672 816 (by decide)
    rw [allocation_slice _ 672 _ (by decide)] at away
    exact away

set_option maxRecDepth 8192 in
theorem wrapper_success_of_regions (base : BitVec 64) (s : CPU) (key : AES128Key) (input : ByteArray)
    {m n : Nat} (r : WrapperCallRegions base s m n)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (encodedInput : ∀ i (fit : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) (literals : CtrLiteralsLoaded base s.mem) :
    CtrNativeRun base s (wrapperSuccessEvents s) (executeCtrSuccess s) ∧
      (wrapperSuccessEvents s).length ≤ 55 + expandBudget + wrapperXorBudget s ∧
      WrapperSuccessResult s (executeCtrSuccess s) key input := by
  have geometry := wrapper_success_access_of_regions base s r key pc aligned room encodedKey literals
  exact wrapper_success_replay_of_regions base s key input r.entry r.expand r.capacity r.outputWrite pc aligned link room
    length encodedKey encodedInput geometry r.xor code entry

end Crypto.AES128CTR.RISCV64
