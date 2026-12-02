import Proofs.AES128CTR.X86WrapperSuccessRegions
import Proofs.AES128CTR.X86ExpandGeometry
import Proofs.AES128CTR.X86CtrGeometry

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.ChaCha20 (atByte atByte_add)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory store64_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

structure WrapperCallRegions (base : Val) (a : Authority) (s : Cpu) (m n : Nat) : Prop where
  grants : WrapperSuccessRegions base a s m n
  stackInput : (wrapperAllocation s).Disjoint (wrapperInputRegion s m)
  stackOutput : (wrapperAllocation s).Disjoint (wrapperOutputRegion s n)
  stackKey : (wrapperAllocation s).Disjoint (expandKeyRegion s)
  stackCounter : (wrapperAllocation s).Disjoint (ctrCounterRegion s)
  stackLiterals : (wrapperAllocation s).Disjoint (literalRegion base)
  inputOutput : (wrapperInputRegion s m).Disjoint (wrapperOutputRegion s n)
  counterOutput : (ctrCounterRegion s).Disjoint (wrapperOutputRegion s n)
  outputLiterals : (wrapperOutputRegion s n).Disjoint (literalRegion base)

private theorem wrapper_saved_slice (s : Cpu) (size : Nat) :
    regionSlice (wrapperAllocation s) 1376 size = ⟨savedBase s, size⟩ := by
  change (⟨s.regs.get .rsp - 48#64 - 712#64 - 664#64 + 1376#64, size⟩ : Region) =
    ⟨s.regs.get .rsp - 48#64, size⟩
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem wrapper_link_slice (s : Cpu) :
    regionSlice (wrapperAllocation s) 656 8 = ⟨wrapperStack s - 8#64, 8⟩ := by
  change (⟨wrapperStack s - 664#64 + 656#64, 8⟩ : Region) = _
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem wrapper_table_slice (s : Cpu) :
    regionSlice (wrapperAllocation s) 664 704 = ⟨wrapperStack s, 704⟩ := by
  change (⟨wrapperStack s - 664#64 + 664#64, 704⟩ : Region) = _
  rw [BitVec.sub_add_cancel]

private theorem allocation_outside_slice {base : Val} {a : Authority} {s : Cpu} {m n : Nat}
    (r : WrapperCallRegions base a s m n) (p : Val) (off : ¬(wrapperAllocation s).Contains p)
    (start size : Nat) (fit : start + size ≤ 1432) :
    size ≤ (p - (regionSlice (wrapperAllocation s) start size).base).toNat :=
  caller_outside_delta _ (regionSlice_valid _ _ _ r.grants.stackValid fit) p
    (fun h => off (regionSlice_inside _ _ _ r.grants.stackValid fit p h))

theorem wrapper_work_outside {base : Val} {a : Authority} {s : Cpu} {m n : Nat}
    (r : WrapperCallRegions base a s m n) (p : Val) (off : ¬(wrapperAllocation s).Contains p) :
    664 ≤ (p - (wrapperStack s - 664#64)).toNat := by
  have away := allocation_outside_slice r p off 0 664 (by decide)
  change 664 ≤ (p - (wrapperStack s - 664#64 + 0#64)).toNat at away
  rwa [BitVec.add_zero] at away

theorem wrapper_saved_outside {base : Val} {a : Authority} {s : Cpu} {m n : Nat}
    (r : WrapperCallRegions base a s m n) (p : Val) (off : ¬(wrapperAllocation s).Contains p) :
    48 ≤ (p - savedBase s).toNat := by
  have away := allocation_outside_slice r p off 1376 48 (by decide)
  rw [wrapper_saved_slice] at away
  exact away

theorem wrapper_io_outside {base : Val} {a : Authority} {s : Cpu} {m n : Nat}
    (r : WrapperCallRegions base a s m n) (p : Val) (off : ¬(wrapperAllocation s).Contains p)
    (header : 16 ≤ (p - wrapperHeaderBase s).toNat) : OutsideWrapperIO s p ∧ 48 ≤ (p - savedBase s).toNat := by
  have table := allocation_outside_slice r p off 664 704 (by decide)
  rw [wrapper_table_slice] at table
  exact ⟨⟨table, wrapper_work_outside r p off, header⟩, wrapper_saved_outside r p off⟩

private theorem wrapper_header_outside {base : Val} {a : Authority} {s : Cpu} {m n : Nat}
    (r : WrapperCallRegions base a s m n) (room : 24 ≤ n)
    (p : Val) (off : ¬(wrapperOutputRegion s n).Contains p) : 16 ≤ (p - wrapperHeaderBase s).toNat :=
  caller_outside_delta (regionSlice (wrapperOutputRegion s n) 8 16)
    (regionSlice_valid _ _ _ r.grants.entry.outputValid room) p (fun h =>
      off (regionSlice_inside _ _ _ r.grants.entry.outputValid room p h))

attribute [local irreducible] wrapperGuard wrapperExpandEntry wrapperReady wrapperExpanded

set_option maxRecDepth 8192 in
private theorem wrapper_expand_access_of_regions (base : Val) (a : Authority) (s : Cpu) {m n : Nat}
    (r : WrapperCallRegions base a s m n) (key : AES128Key)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    WrapperExpandAccess base s := by
  let guarded := wrapperGuard s
  let call := wrapperExpandEntry guarded
  have header := wrapper_header_read_of_regions r.grants.entry
  have failure : canonical (wrapperPC base 0x6f) = true := image _ (by decide)
  have target : canonical (expandPC base 0) = true := image _ (by decide)
  obtain ⟨guard, branch⟩ := wrapper_guard_effect base s live pc header failure
  have cursor : guarded.rip = wrapperPC base 0x36 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have args : call = _ := wrapper_expand_call_effect base guarded guard.live cursor target
  have sp : call.regs.get .rsp = wrapperStack s - 8#64 := by rw [args, Regs.get_set_same, guard.stack]
  have input : call.regs.get .rdi = s.regs.get .rdi := by
    rw [args]
    simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using guard.key
  have output : call.regs.get .rsi = wrapperStack s := by
    rw [args]
    simpa (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same] using guard.stack
  have memory : call.mem = (pushedMemory s 6).writeSize .q (wrapperStack s - 8#64) (wrapperPC base 0x41) := by
    rw [show call.mem = _ from congrArg Cpu.mem args, guard.memory, guard.stack]
  have work : expandStackRegion call = regionSlice (wrapperAllocation s) 0 664 := by
    unfold expandStackRegion expandStack Crypto.Poly1305.X86_64.callerStack regionSlice wrapperAllocation
    rw [sp]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have slots : expandScheduleRegion call = regionSlice (wrapperAllocation s) 664 704 := by
    rw [wrapper_table_slice, expandScheduleRegion, output]
  have keyRegion : expandKeyRegion call = expandKeyRegion s := by unfold expandKeyRegion; rw [input]
  have stackIn := regionSlice_inside _ 0 664 r.grants.stackValid (by change _ ≤ 1432; decide)
  have slotsIn := regionSlice_inside _ 664 704 r.grants.stackValid (by change _ ≤ 1432; decide)
  have shape : ExpandLayout base call := by
    refine ⟨?_, by rw [keyRegion]; exact r.grants.keyValid, ?_, r.grants.literals.valid, ?_, ?_, ?_, ?_⟩
    · rw [work]; exact regionSlice_valid _ _ _ r.grants.stackValid (by change _ ≤ 1432; decide)
    · rw [slots]; exact regionSlice_valid _ _ _ r.grants.stackValid (by change _ ≤ 1432; decide)
    · rw [work, keyRegion]; exact disjoint_subsets r.stackKey stackIn (fun _ h => h)
    · rw [work, slots]; exact regionSlices_disjoint _ _ _ _ _ r.grants.stackValid (by decide) (by change _ ≤ 1432; decide)
    · rw [work]; exact disjoint_subsets r.stackLiterals stackIn (fun _ h => h)
    · rw [slots]; exact disjoint_subsets r.stackLiterals slotsIn (fun _ h => h)
  have noLink (p : Val) (off : ¬(wrapperAllocation s).Contains p) : 8 ≤ (p - (wrapperStack s - 8#64)).toNat := by
    have h := allocation_outside_slice r p off 656 8 (by decide)
    rw [wrapper_link_slice] at h
    exact h
  have keyAway (i : Fin 16) : ¬(wrapperAllocation s).Contains (atByte (s.regs.get .rdi) i.val) :=
    fun h => r.stackKey _ ⟨h, caller_region_contains_offset _ r.grants.keyValid i.val i.isLt⟩
  have callBytes (i : Fin 16) : call.mem.read (call.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec := by
    rw [input, memory]
    change ((pushedMemory s 6).writeSize .q (wrapperStack s - 8#64) (wrapperPC base 0x41)).read
      (atByte (s.regs.get .rdi) i.val) = _
    exact (store64_outside _ _ _ _ (noLink _ (keyAway i))).trans
      ((encrypt4_pushes_outside s _ (wrapper_saved_outside r _ (keyAway i))).trans (encoded i))
  have callLiterals : CtrLiteralsLoaded base call.mem := by
    intro i
    have member := caller_region_contains_offset _ r.grants.literals.valid i.val i.isLt
    have off : ¬(wrapperAllocation s).Contains ((literalRegion base).base + BitVec.ofNat 64 i.val) :=
      fun h => r.stackLiterals _ ⟨h, member⟩
    rw [memory, store64_outside _ _ _ _ (noLink _ off), encrypt4_pushes_outside s _ (wrapper_saved_outside r _ off)]
    exact loaded i
  have leaf := expand_access_of_regions base call key shape ((congrArg Cpu.ms args).trans guard.live)
    (congrArg Cpu.rip args) image callLiterals callBytes
  exact ⟨header, failure, target, image _ (by decide), leaf,
    fun i => wrapper_saved_outside r _ (keyAway i), fun i => noLink _ (keyAway i)⟩

set_option maxRecDepth 8192 in
private theorem wrapper_io_access_of_regions {base : Val} {a : Authority} {s : Cpu} {m n : Nat}
    (r : WrapperCallRegions base a s m n) (expansion : WrapperExpandAccess base s)
    (room : 24 ≤ n) (image : canonicalSpan base (literalsOffset + literals.size)) : WrapperIOAccess base s := by
  refine ⟨expansion, image _ (by decide), ?_, ?_⟩
  · intro j
    let p := s.regs.get .rdx + 8#64 + BitVec.ofNat 64 j.val
    have here : (wrapperInputRegion s m).Contains p := by
      dsimp only [p]
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ r.grants.entry.inputValid _ (by
        change 8 + j.val < m
        have := j.isLt
        have := r.grants.entry.inputHeader
        omega)
    exact wrapper_io_outside r p (fun h => r.stackInput p ⟨h, here⟩)
      (wrapper_header_outside r room p (fun h => r.inputOutput p ⟨here, h⟩))
  · intro i j k
    let table := regionSlice (wrapperAllocation s) 664 704
    have within : 64 * i.val + 8 * j.val + k.val < table.bytes := by
      have := i.isLt; have := j.isLt; have := k.isLt; change _ < 704; omega
    have valid : table.Valid := regionSlice_valid _ _ _ r.grants.stackValid (by change _ ≤ 1432; decide)
    have apart := disjoint_subsets r.stackOutput (regionSlice_inside _ 664 704 r.grants.stackValid (by change _ ≤ 1432; decide))
      (fun _ h => h)
    have away := region_subrange_outside valid r.grants.entry.outputValid apart _ 8 16 within room
    change 16 ≤ ((regionSlice (wrapperAllocation s) 664 704).base +
      BitVec.ofNat 64 (64 * i.val + 8 * j.val + k.val) - wrapperHeaderBase s).toNat at away
    rw [wrapper_table_slice] at away
    simpa only [wrapperScheduleSlot, laneAddress, BitVec.ofNat_add, BitVec.add_assoc] using away


set_option maxRecDepth 8192 in
private theorem wrapper_helper_access (base : Val) (a : Authority) (s expanded call : Cpu) (key : AES128Key)
    {m n : Nat} (r : WrapperCallRegions base a s m n)
    (setup : WrapperReadyEffect base s expanded call key)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    CtrXorLeafAccess base call .full (aes128Expand key) := by
  let stack := wrapperAllocation s
  let sourceOffset := (s.mem.readSize .q (s.regs.get .rdx + 8#64)).toNat
  let size := (wrapperInputCount s).toNat
  have work : ctrStackAllocation call = regionSlice stack 112 552 := by
    unfold ctrStackAllocation ctrXorStack Crypto.Poly1305.X86_64.callerStack regionSlice stack wrapperAllocation
    rw [setup.stack]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have keys : ctrScheduleRegion call = regionSlice stack 664 704 := by
    rw [show regionSlice stack 664 704 = _ from wrapper_table_slice s, ctrScheduleRegion, setup.schedulePtr]
  have counter : ctrCounterRegion call = ctrCounterRegion s := by unfold ctrCounterRegion; rw [setup.counter]
  have source : ctrSourceRegion call = regionSlice (wrapperInputRegion s m) sourceOffset size := by
    unfold ctrSourceRegion regionSlice wrapperInputRegion
    rw [setup.length, setup.source, wrapperSource]
    rw [show BitVec.ofNat 64 sourceOffset = s.mem.readSize .q (s.regs.get .rdx + 8#64) from BitVec.ofNat_toNat 64 _]
  have target : ctrTargetRegion call = regionSlice (wrapperOutputRegion s n) 24 size := by
    unfold ctrTargetRegion regionSlice wrapperOutputRegion
    rw [setup.length, setup.target, wrapperTarget]
  have span : 24 + size ≤ n := room.trans r.grants.outputCapacity
  have sIn := regionSlice_inside stack 112 552 r.grants.stackValid (by change _ ≤ 1432; decide)
  have kIn := regionSlice_inside stack 664 704 r.grants.stackValid (by change _ ≤ 1432; decide)
  have iIn := regionSlice_inside (wrapperInputRegion s m) sourceOffset size r.grants.entry.inputValid r.grants.inputPayload
  have oIn := regionSlice_inside (wrapperOutputRegion s n) 24 size r.grants.entry.outputValid span
  have access : CtrXorLayout base call := by
    refine ⟨?_, by rw [counter]; exact r.grants.ctrCounterValid, ?_, ?_, ?_, r.grants.literals.valid,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [work]; exact regionSlice_valid _ _ _ r.grants.stackValid (by change _ ≤ 1432; decide)
    · rw [keys]; exact regionSlice_valid _ _ _ r.grants.stackValid (by change _ ≤ 1432; decide)
    · rw [source]; exact regionSlice_valid _ _ _ r.grants.entry.inputValid r.grants.inputPayload
    · rw [target]; exact regionSlice_valid _ _ _ r.grants.entry.outputValid span
    · rw [work, keys]; exact regionSlices_disjoint _ _ _ _ _ r.grants.stackValid (by decide) (by change _ ≤ 1432; decide)
    · rw [work, counter]; exact disjoint_subsets r.stackCounter sIn (fun _ h => h)
    · rw [work, source]; exact disjoint_subsets r.stackInput sIn iIn
    · rw [work, target]; exact disjoint_subsets r.stackOutput sIn oIn
    · rw [work]; exact disjoint_subsets r.stackLiterals sIn (fun _ h => h)
    · rw [source, target]; exact disjoint_subsets r.inputOutput iIn oIn
    · rw [keys, target]; exact disjoint_subsets r.stackOutput kIn oIn
    · rw [target]; exact disjoint_subsets (regions_disjoint_swap r.outputLiterals) (fun _ h => h) oIn
  have values : CtrXorSchedule call (aes128Expand key) := by
    intro i b
    rw [setup.schedulePtr]
    change blockInPlanes (encryptReadPlanes call (wrapperScheduleSlot s i)) b = _
    rw [setup.values]
    exact schedulePlanes_block key i b
  have constants : CtrLiteralsLoaded base call.mem := by
    intro i
    let p := (literalRegion base).base + BitVec.ofNat 64 i.val
    have member : (literalRegion base).Contains p := caller_region_contains_offset _ r.grants.literals.valid _ i.isLt
    have outside := wrapper_io_outside r p (fun h => r.stackLiterals p ⟨h, member⟩)
      (wrapper_header_outside r (by omega) p (fun h => r.outputLiterals p ⟨h, member⟩))
    exact (setup.frame p outside.1).trans ((encrypt4_pushes_outside s p outside.2).trans (loaded i))
  exact ctr_xor_separation_of_regions base call .full (aes128Expand key) setup.live setup.pc access setup.mode image constants values

private theorem wrapper_source_inside {base : Val} {a : Authority} {s : Cpu} {m n : Nat}
    (r : WrapperCallRegions base a s m n) (i : Nat) (fit : i < (wrapperInputCount s).toNat) :
    (wrapperInputRegion s m).Contains (atByte (wrapperSource s) i) := by
  let off := s.mem.readSize .q (s.regs.get .rdx + 8#64)
  have range := r.grants.inputPayload
  have source : wrapperSource s = atByte (s.regs.get .rdx) off.toNat := by
    unfold wrapperSource atByte
    rw [show BitVec.ofNat 64 off.toNat = off from BitVec.ofNat_toNat 64 _]
  rw [source, atByte_add]
  exact caller_region_contains_offset _ r.grants.entry.inputValid (off.toNat + i)
    (by change _ < m; change off.toNat + (wrapperInputCount s).toNat ≤ m at range; omega)

set_option maxRecDepth 8192 in
theorem wrapper_success_access_of_regions (base : Val) (a : Authority) (s : Cpu) {m n : Nat}
    (r : WrapperCallRegions base a s m n) (key : AES128Key) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    WrapperSuccessAccess base s key := by
  have span : 24 + (wrapperInputCount s).toNat ≤ n := room.trans r.grants.outputCapacity
  have headerFits : 24 ≤ n := by omega
  have expand := wrapper_expand_access_of_regions base a s r key live pc room encoded image loaded
  have io := wrapper_io_access_of_regions r expand headerFits image
  have setup := wrapper_ready_effect base s key live pc room io encoded
  have helper := wrapper_helper_access base a s (wrapperExpanded s) (wrapperReady s) key r setup room image loaded
  refine ⟨io, helper, image _ (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · intro i fit
    have here := wrapper_source_inside r i fit
    exact wrapper_io_outside r _ (fun h => r.stackInput _ ⟨h, here⟩)
      (wrapper_header_outside r headerFits _ (fun h => r.inputOutput _ ⟨here, h⟩))
  · intro i
    have here := caller_region_contains_offset _ r.grants.ctrCounterValid i.val i.isLt
    exact wrapper_io_outside r _ (fun h => r.stackCounter _ ⟨h, here⟩)
      (wrapper_header_outside r headerFits _ (fun h => r.counterOutput _ ⟨here, h⟩))
  · intro i j
    let p := savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    let saved := regionSlice (wrapperAllocation s) 1376 56
    have onStack : (wrapperAllocation s).Contains p := by
      apply regionSlice_inside _ 1376 56 r.grants.stackValid (by change _ ≤ 1432; decide)
      have good : saved.Valid := regionSlice_valid _ _ _ r.grants.stackValid (by change _ ≤ 1432; decide)
      have byte := caller_region_contains_offset _ good (8 * i.val + j.val)
        (by change _ < 56; have := i.isLt; have := j.isLt; omega)
      change saved.Contains p
      rw [show saved = _ from wrapper_saved_slice s 56]
      dsimp only [saved] at byte
      rw [wrapper_saved_slice, BitVec.ofNat_add, ← BitVec.add_assoc] at byte
      exact byte
    have off : ¬(wrapperOutputRegion s n).Contains p := fun h => r.stackOutput p ⟨onStack, h⟩
    exact ⟨wrapper_header_outside r headerFits p off, caller_outside_delta
      (regionSlice (wrapperOutputRegion s n) 24 (wrapperInputCount s).toNat)
      (regionSlice_valid _ _ _ r.grants.entry.outputValid span) p
      (fun h => off (regionSlice_inside _ _ _ r.grants.entry.outputValid span p h))⟩
  · intro j
    have here := caller_region_contains_offset _ r.grants.entry.outputValid (8 + j.val)
      (by change _ < n; have := j.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at here
    exact wrapper_work_outside r _ (fun h => r.stackOutput _ ⟨h, here⟩)
  · intro j
    let output := wrapperOutputRegion s n
    have here := caller_region_contains_offset output r.grants.entry.outputValid j.val
      (by change _ < n; have := j.isLt; omega)
    have first := caller_region_contains_offset (regionSlice output 0 8)
      (regionSlice_valid _ _ _ r.grants.entry.outputValid (by change _ ≤ n; omega)) j.val j.isLt
    have off : 16 ≤ (atByte (s.regs.get .rcx) j.val - wrapperHeaderBase s).toNat := by
      apply caller_outside_delta (regionSlice output 8 16) (regionSlice_valid _ _ _ r.grants.entry.outputValid headerFits)
      intro h
      have eq : (regionSlice output 0 8).base = output.base := BitVec.add_zero _
      rw [eq] at first
      exact regionSlices_disjoint output 0 8 8 16 r.grants.entry.outputValid (by decide) headerFits _ ⟨first, h⟩
    exact wrapper_io_outside r _ (fun h => r.stackOutput _ ⟨h, here⟩) off

set_option maxRecDepth 8192 in
theorem wrapper_success_of_regions (base : Val) (s : Cpu) (a : Authority) (key : AES128Key) (input : ByteArray)
    {m n : Nat} (r : WrapperCallRegions base a s m n)
    (live : s.ms = none) (pc : s.rip = wrapperPC base 0) (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec)
    (encodedInput : ∀ i (fit : i < input.size), s.mem.read (atByte (wrapperSource s) i) = input[i].toBitVec)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a)
    (image : canonicalSpan base (literalsOffset + literals.size)) (loaded : CtrLiteralsLoaded base s.mem) :
    CtrNativeRun base a s (wrapperSuccessEvents s) (executeCtrSuccess s) ∧
      (wrapperSuccessEvents s).length ≤ 40 + expandBudget + wrapperXorBudget s ∧
      WrapperSuccessResult s (executeCtrSuccess s) key input := by
  have access := wrapper_success_access_of_regions base a s r key live pc room encodedKey image loaded
  exact wrapper_success_replay_of_regions base s a key input r.grants live pc link room length encodedKey encodedInput
    access code entry

end Crypto.AES128CTR.X86_64
