import Proofs.HKDFSHA256.X86ExpandSeedCode
import Proofs.HKDFSHA256.X86ExpandInfo
import Proofs.HKDFSHA256.SeedMemory

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Baseline Crypto.Reference EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint EncodedByteList)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution WriteWord ReadWord rangeEvents enteredFrame)

set_option maxRecDepth 8192
set_option maxHeartbeats 5700000

def progressCell (s : Cpu) : Val := localStack s + 96#64

structure LoopInvariant (base : Val) (b : ExpandBuffers) (s head : Cpu)
    (prk info : ByteList) (length iteration : Nat) : Prop where
  pc : head.rip = routineAddress base expand + 0xaa#64
  sp : head.regs.get .rsp = localStack s
  live : head.ms = none
  df : head.flags.df = false
  scratch : head.regs.get .r12 = b.scratch.base
  output : head.regs.get .r13 = b.output.base
  lengthValue : head.regs.get .r14 = BitVec.ofNat 64 length
  counter : head.regs.get .r15 = BitVec.ofNat 64 (iteration + 1)
  infoLength : head.regs.get .rbx = BitVec.ofNat 64 info.bytes.size
  produced : head.mem.readSize .q (progressCell s) = BitVec.ofNat 64 (32 * iteration)
  infoAt : ∀ i : Fin info.bytes.size, head.mem.read (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  keyAt : ∀ i : Fin 64, head.mem.read (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  previousAt : ∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
    head.mem.read (localStack s + 64#64 + BitVec.ofNat 64 i.val) =
      (Hkdf.block prk.bytes info.bytes iteration)[i.val]!.toBitVec
  innerSize : head.mem.readSize .q (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  outputSize : head.mem.readSize .q b.output.base = BitVec.ofNat 64 b.output.bytes
  outputOffset : head.mem.readSize .q (b.output.base + 8#64) = 24#64
  outputCount : head.mem.readSize .q (b.output.base + 16#64) = BitVec.ofNat 64 length
  outputAt : ∀ i : Fin (hkdfPrefix prk.bytes info.bytes length iteration).size,
    head.mem.read (b.output.base + 24#64 + BitVec.ofNat 64 i.val) =
      (hkdfPrefix prk.bytes info.bytes length iteration)[i.val]!.toBitVec
  spills : ∀ p, (savedFrame s).Contains p → head.mem.read p = (enteredFrame .hkdfExpand s).mem.read p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → head.mem.read p = s.mem.read p
  scratchInner : ∀ prev, iteration = prev + 1 →
    Crypto.HMACSHA256.EncodedByteList (byteView head.mem) (b.scratch.base + 8#64) (hkdfBlockInner prk info prev b.scratch.bytes)
  zeroFrame : iteration = 0 →
    ∀ p, ¬ b.stack.Contains p → ¬ (regionSlice b.scratch 8 8).Contains p →
      ¬ (regionSlice b.scratch 128 info.bytes.size).Contains p → ¬ (expandOutputWritten b length).Contains p →
      head.mem.read p = s.mem.read p

theorem ExpandLocalCall.progress_slice {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    regionSlice b.stack (extra + 104) 8 = ⟨progressCell s, 8⟩ := by
  rw [(c.top_slice 104 8 (by decide))]
  simp only [progressCell, localStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem ExpandLocalCall.progress_write {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion) :
    WriteWord au (progressCell s) := by
  intro i hi
  have p : (regionSlice b.stack (extra + 104) 8).Contains (progressCell s + BitVec.ofNat 64 i) := by
    rw [c.progress_slice]
    exact caller_region_contains_offset _ (c.progress_slice ▸ c.slice_valid (extra + 104) 8 (by first | decide | omega)) i hi
  exact ⟨c.stack_canonical (c.stack_inside (extra + 104) 8 (by first | decide | omega) p), c.writable_slice (extra + 104) 8 (by first | decide | omega) p⟩

theorem ExpandLocalCall.header_rights {base au s b prk info length} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (room : ExpandRoom b info length) :
    WriteWord au (b.output.base + 8#64) ∧ WriteWord au (b.output.base + 16#64) ∧
      ReadWord au b.scratch.base ∧ WriteWord au (b.scratch.base + 8#64) := by
  have outputRoom : 24 + length ≤ b.output.bytes := room.output
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have outputWrite (off : Nat) (inside : off + 8 ≤ 24) :
      WriteWord au (b.output.base + BitVec.ofNat 64 off) := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have on := caller_region_contains_offset _ c.valid.output (off + i) (by change i < 8 at hi; omega)
    exact ⟨c.canonicalBuffers _ (.inr (.inr (.inl on))), c.writableOutput _ on⟩
  refine ⟨outputWrite 8 (by first | decide | omega), outputWrite 16 (by first | decide | omega), ?_, ?_⟩
  · intro i hi
    have on := caller_region_contains_offset _ c.valid.scratch i (by change i < 8 at hi; omega)
    exact ⟨c.canonicalBuffers _ (.inr (.inl on)), c.readableScratch _ on⟩
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have on := caller_region_contains_offset _ c.valid.scratch (8 + i) (by change i < 8 at hi; omega)
    exact ⟨c.canonicalBuffers _ (.inr (.inl on)), c.writableScratch _ on⟩

theorem ExpandLocalCall.seed_loop {base au s b prk info length ready events pre} (c : ExpandLocalCall base au s b prk info length extra textRegion)
    (room : ExpandRoom b info length) (loadedAt : expand.Loaded (routineAddress base expand) pre.mem.read)
    (prior : LinkedExecution base au pre events ready)
    (state : InfoResult base b s ready prk info length) :
    ∃ out obs, LinkedExecution base au ready obs out ∧ LoopInvariant base b s out prk info length 0 ∧
      obs = rangeEvents seedHeaderCode ready ++ rangeEvents seedCounterCode (seedHeaderState ready) := by
  let header := seedHeaderState ready
  let out := seedCounterState header
  let progress := regionSlice b.stack (extra + 104) 8
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have outRoom : 24 + length ≤ b.output.bytes := room.output
  have frame : MemoryFrame
      (fun p => b.stack.Contains p ∨ (regionSlice b.scratch 128 info.bytes.size).Contains p)
      (byteView s.mem) (byteView ready.mem) := by
    intro p off
    exact congrArg (fun v => some (none, v)) (state.frame p (fun h => off (.inl h)) (fun h => off (.inr h)))
  obtain ⟨capacity, seeded⟩ := seed_header_memory c.valid c.data room frame
  obtain ⟨offset, count, capRead, capWrite⟩ := c.header_rights room
  have loaded := prior.keeps_routine expand loadedAt (fun i hi => (c.text i hi).2.2)
  have front := seed_header_fetched ready state.pc state.live state.df loaded c.text
    ((congrArg (· + 8#64) state.output).symm ▸ offset)
    ((congrArg (· + 16#64) state.output).symm ▸ count) (state.scratch.symm ▸ capRead)
    ((congrArg (· + 8#64) state.scratch).symm ▸ capWrite)
  have atCounter : header.rip = routineAddress base expand + 0x9b#64 := by
    change ready.rip + 25#64 = _
    rw [state.pc, BitVec.add_assoc]
    rfl
  have rsp : header.regs.get .rsp = localStack s := by
    simp (config := {decide := true}) only [header, seedHeaderState, Regs.get_set_ne, state.sp]
  have slot : header.regs.get .rsp + 96#64 = progressCell s := congrArg (· + 96#64) rsp
  have headerLive : header.ms = none := state.live
  have headerDF : header.flags.df = false := by
    simpa only [header, seedHeaderState, Flags.sub, Flags.fromResult] using state.df
  have back := seed_counter_fetched header atCounter headerLive headerDF
    ((prior.append front).keeps_routine expand loadedAt (fun i hi => (c.text i hi).2.2))
    c.text (slot.symm ▸ c.progress_write)
  have memory : byteView header.mem = seedHeaderMemory b length (byteView ready.mem) := by
    have h : (seedOutput ready).readSize .q (ready.regs.get .r12) - 8#64 = BitVec.ofNat 64 (b.scratch.bytes - 8) := by
      rw [state.scratch, byteView_read64]
      simpa only [seedOutput, state.output, state.lengthValue, byteView_write64] using capacity
    change byteView ((seedOutput ready).writeSize .q (ready.regs.get .r12 + 8#64) _) = _
    rw [h]
    simp only [seedOutput, seedHeaderMemory, byteView_write64, state.scratch, state.output, state.lengthValue]
  have progressFrame : MemoryFrame progress.Contains (byteView header.mem) (byteView out.mem) := by
    change MemoryFrame progress.Contains (byteView header.mem) (byteView (header.mem.writeSize .q
      (header.regs.get .rsp + 96#64) 0#64))
    rw [byteView_write64, slot]
    have reg := word_write_frame (byteView header.mem) progress 0 0#64 (c.slice_valid (extra + 104) 8 (by first | decide | omega))
      (by change 8 ≤ 8; decide)
    have addr : progress.base = progressCell s := congrArg Region.base c.progress_slice
    simpa only [addr, BitVec.add_zero] using reg
  have noScratch (p : Val) (on : b.scratch.Contains p) : ¬ progress.Contains p :=
    fun hit => c.valid.stackScratch p ⟨c.stack_inside (extra + 104) 8 (by first | decide | omega) hit, on⟩
  have noOutput (p : Val) (on : b.output.Contains p) : ¬ progress.Contains p :=
    fun hit => c.valid.stackOutput p ⟨c.stack_inside (extra + 104) 8 (by first | decide | omega) hit, on⟩
  have keep (r : GPR) (no15 : r ≠ .r15) (noA : r ≠ .rax) : out.regs.get r = ready.regs.get r := by
    simp only [out, seedCounterState, header, seedHeaderState, Regs.get_set_ne _ _ _ _ no15.symm,
      Regs.get_set_ne _ _ _ _ noA.symm]
  have pc : out.rip = routineAddress base expand + 0xaa#64 := by
    change header.rip + 15#64 = _
    rw [atCounter, BitVec.add_assoc]
    rfl
  have stableScratch : (byteView out.mem).read64 (b.scratch.base + 8#64) =
      (byteView header.mem).read64 (b.scratch.base + 8#64) :=
    progressFrame.read_word b.scratch c.valid.scratch noScratch 8 (by first | decide | omega)
  have stableOutput (off : Nat) (fit : off + 8 ≤ 24) :
      out.mem.readSize .q (b.output.base + BitVec.ofNat 64 off) =
        (seedHeaderMemory b length (byteView ready.mem)).read64 (b.output.base + BitVec.ofNat 64 off) := by
    rw [byteView_read64, progressFrame.read_word b.output c.valid.output noOutput off (by first | decide | omega), memory]
  refine ⟨out, _, front.append back, ⟨pc, (keep _ (by first | decide | omega) (by first | decide | omega)).trans state.sp,
    headerLive, headerDF,
    (keep _ (by first | decide | omega) (by first | decide | omega)).trans state.scratch, (keep _ (by first | decide | omega) (by first | decide | omega)).trans state.output,
    (keep _ (by first | decide | omega) (by first | decide | omega)).trans state.lengthValue, ?_,
    (keep _ (by first | decide | omega) (by first | decide | omega)).trans state.infoCount, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simp only [out, seedCounterState, Regs.get_set_same]
  · change (header.mem.writeSize .q (header.regs.get .rsp + 96#64) 0#64).readSize .q (progressCell s) = _
    rw [slot]
    exact read64_write64 _ _ _
  · intro i
    have on : b.scratch.Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.scratch _ (by have := i.isLt; omega)
    rw [← byteView_read out.mem, progressFrame.read8 (noScratch _ on), memory]
    exact (seeded.infoStable i).trans (state.infoAt i)
  · intro i
    have addr : (regionSlice b.stack (extra + 8) 64).base = localStack s :=
      congrArg Region.base ((c.top_slice 8 64 (by decide)))
    have on : (regionSlice b.stack (extra + 8) 64).Contains (localStack s + BitVec.ofNat 64 i.val) := by
      rw [← addr]
      exact caller_region_contains_offset _ (c.slice_valid (extra + 8) 64 (by first | decide | omega)) i.val i.isLt
    have stack := c.stack_inside (extra + 8) 64 (by first | decide | omega) on
    have off : ¬ progress.Contains (localStack s + BitVec.ofNat 64 i.val) := by
      intro hit
      exact regionSlices_disjoint _ (extra + 8) 64 (extra + 104) 8 c.valid.stack (by first | decide | omega) (c.stack_bytes.symm ▸ (by first | decide | omega)) _ ⟨on, hit⟩
    rw [← byteView_read out.mem, progressFrame.read8 off, memory, read8_of_cell _ (seeded.stackStable _ stack)]
    exact state.keyAt i
  · intro i
    exact Fin.elim0 i
  · rw [byteView_read64, stableScratch, memory]
    exact seeded.scratchSize
  · have zero := stableOutput 0 (by first | decide | omega)
    simp only [BitVec.add_zero] at zero
    exact zero.trans seeded.outputSize
  · exact (stableOutput 8 (by first | decide | omega)).trans seeded.outputOffset
  · exact (stableOutput 16 (by first | decide | omega)).trans seeded.outputCount
  · intro i
    have bound := i.isLt
    simp only [hkdfPrefix_size, Nat.mul_zero, Nat.min_zero] at bound
    omega
  · intro p on
    have off : ¬ progress.Contains p := by
      intro hit
      exact regionSlices_disjoint _ (extra + 104) 8 (extra + 112) 48 c.valid.stack (by first | decide | omega)
        (c.stack_bytes.symm ▸ (by first | decide | omega)) _ ⟨hit, c.saved_slice ▸ on⟩
    rw [← byteView_read out.mem, progressFrame.read8 off, memory,
      read8_of_cell _ (seeded.stackStable p (c.saved_inside p on))]
    exact state.spills p on
  · intro p stack scratch output
    rw [← byteView_read out.mem, progressFrame.read8 (fun h => stack (c.stack_inside (extra + 104) 8 (by first | decide | omega) h)),
      memory, read8_of_cell _ (seeded.frame _ stack scratch output)]
    rfl

  · intro i impossible
    omega
  · intro _ p stack size infoOff output
    rw [← byteView_read out.mem, progressFrame.read8 (fun h => stack (c.stack_inside _ _ (by omega) h)),
      memory, read8_of_cell _ (seeded.exactFrame _ stack size infoOff output)]
    rfl

theorem ExpandCall.seed_loop {base au s b prk info length ready events} (c : ExpandCall base au s b prk info length)
    (room : ExpandRoom b info length) (prior : LinkedExecution base au s events ready)
    (state : InfoResult base b s ready prk info length) :
    ∃ out obs, LinkedExecution base au ready obs out ∧ LoopInvariant base b s out prk info length 0 ∧
      obs = rangeEvents seedHeaderCode ready ++ rangeEvents seedCounterCode (seedHeaderState ready) :=
  c.toExpandLocalCall.seed_loop room c.loaded prior state

end Crypto.HKDFSHA256.X86_64
