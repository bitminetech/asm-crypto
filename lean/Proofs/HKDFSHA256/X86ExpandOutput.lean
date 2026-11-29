import Proofs.HKDFSHA256.X86ExpandDigest
import Proofs.HKDFSHA256.X86ExpandOutputFetch
import Proofs.HKDFSHA256.OutputMemory

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution copyByte copySteps copyEvents copySteps_prefix
  copyByte_empty rangeEvents linked_copy_fetched_observes fetch_rights store64_outside)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

structure CopyArguments (base : Val) (b : ExpandBuffers) (s ready args : Cpu) (length i : Nat) : Prop where
  pc : args.rip = routineAddress base expand + 0x1bb#64
  sp : args.regs.get .rsp = localStack s
  source : args.regs.get .rsi = localStack s + 64#64
  destination : args.regs.get .rdi = (blockOutputSlice b length i).base
  count : args.regs.get .rcx = BitVec.ofNat 64 (min (length - 32 * i) 32)
  live : args.ms = none
  df : args.flags.df = false
  mem : args.mem = ready.mem
  kept : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rsi → r ≠ .rdi → args.regs.get r = ready.regs.get r

theorem output_arguments {base b s head ready prk info length i}
    (room : ExpandRoom b info length) (inv : LoopInvariant base b s head prk info length i)
    (d : DigestReady base b s head ready prk info length i) (more : i < hkdfBlockCount length) :
    CopyArguments base b s ready (outputArgs ready) length i := by
  have e := output_effect ready d.live
  have n := (d.kept ⟨4, by decide⟩).trans inv.lengthValue
  have dest := (d.kept ⟨3, by decide⟩).trans inv.output
  have len : length ≤ 8160 := room.lengthBound
  have little := (hkdfMoreBlocks length i).mpr more
  have progress : loopProduced ready = BitVec.ofNat 64 (32 * i) := by
    unfold loopProduced
    rw [d.sp]
    exact d.produced
  have remainingValue : remaining ready = BitVec.ofNat 64 (length - 32 * i) := by
    unfold remaining
    rw [show ready.regs.get .r14 = _ from n, progress]
    exact BitVec.ofNat_sub_ofNat_of_le length (32 * i) (by omega) little.le
  have remainingNat : (remaining ready).toNat = length - 32 * i := by
    rw [remainingValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, e.sp.trans d.sp, e.source.trans (by rw [d.sp]), ?_, ?_, e.live, e.df.trans d.df, e.memory, e.kept⟩
  · rw [e.pc, d.pc, BitVec.add_assoc]
    rfl
  · rw [e.dest, show ready.regs.get .r13 = _ from dest, progress]
    simp only [blockOutputSlice, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [e.count, remainingNat, remainingValue]
    by_cases small : 32 < length - 32 * i
    · rw [if_pos small, Nat.min_eq_right small.le]
    · rw [if_neg small, Nat.min_eq_left (Nat.le_of_not_gt small)]

structure OutputTrace (base : Val) (b : ExpandBuffers) (s ready : Cpu) (length iteration : Nat)
    (events : List Event) where
  copied : Cpu
  copyPC : copied.rip = routineAddress base expand + 0x1bd#64
  copySP : copied.regs.get .rsp = localStack s
  copyLive : copied.ms = none
  shape : events = (rangeEvents outputSetupCode ready ++
    copyEvents (routineAddress base expand + 0x1bb#64) (localStack s + 64#64)
      (blockOutputSlice b length iteration).base (min (length - 32 * iteration) 32)) ++
    rangeEvents stepLoopCode copied

theorem ExpandCall.copy_output {base au s b prk info length i head ready events}
    (c : ExpandCall base au s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base au s events ready) (inv : LoopInvariant base b s head prk info length i)
    (d : DigestReady base b s head ready prk info length i) (more : i < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base au ready obs out ∧ obs.length ≤ 44 ∧
      LoopInvariant base b s out prk info length (i + 1) ∧
      Nonempty (OutputTrace base b s ready length i obs) := by
  let amount := min (length - 32 * i) 32
  let dest := blockOutputSlice b length i
  let args := outputArgs ready
  let payload := copySteps args amount
  let copied := copySteps args (amount + 1)
  let out := stepped copied
  let progress := regionSlice b.stack 800 8
  have fits := output_slice_fits room more
  have lengthBound := room.lengthBound
  have moreBytes := (hkdfMoreBlocks length i).mpr more
  have amountBound : amount ≤ 32 := Nat.min_le_right _ _
  have digestSize : (Hkdf.block prk.bytes info.bytes (i + 1)).size = 32 := Hmac.hmac_size _ _
  have width : amount < 2 ^ 64 := by omega
  have destValid : dest.Valid := regionSlice_valid _ _ _ c.valid.output fits
  have destInside {p : Val} (hit : dest.Contains p) : b.output.Contains p :=
    regionSlice_inside _ _ _ c.valid.output fits p hit
  have destWritten {p : Val} (hit : dest.Contains p) : (expandOutputWritten b length).Contains p := by
    have cap : 24 + length ≤ b.output.bytes := room.output
    have amountFits : amount ≤ length - 32 * i := Nat.min_le_left _ _
    exact Crypto.HMACSHA256.regionSlice_subset _ (24 + 32 * i) amount 8 (16 + length)
      c.valid.output (by omega) (by omega) (by omega) p hit
  have a := output_arguments room inv d more
  have step := output_fetched ready d.pc d.live d.df
    (prior.keeps_routine expand c.loaded (fun j hj => (c.text j hj).2.2)) c.text
    (by rw [d.sp]; exact c.progress_read)
  have through := prior.append step
  have digestAddr : (regionSlice b.stack 768 32).base = localStack s + 64#64 := by
    rw [c.stack_slice 768 32 (by decide)]
    simp only [localStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have srcIn (j : Nat) (hj : j < amount) : b.stack.Contains (args.regs.get .rsi + BitVec.ofNat 64 j) := by
    rw [a.source, ← digestAddr]
    exact c.stack_inside 768 32 (by decide)
      (caller_region_contains_offset _ (c.slice_valid 768 32 (by decide)) j (show j < 32 from hj.trans_le amountBound))
  have dstIn (j : Nat) (hj : j < amount) : b.output.Contains (args.regs.get .rdi + BitVec.ofNat 64 j) := by
    rw [a.destination]
    exact destInside (caller_region_contains_offset _ destValid j hj)
  have apart (j : Nat) (hj : j < amount) :
      amount ≤ (args.regs.get .rsi + BitVec.ofNat 64 j - args.regs.get .rdi).toNat := by
    rw [a.destination]
    exact caller_outside_delta dest destValid _ (fun h => c.valid.stackOutput _ ⟨srcIn j hj, destInside h⟩)
  have decoded : Crypto.HMACSHA256.X86_64.decodeAt expand 0x1bb = some copyByte := by decide +kernel
  have copy := linked_copy_fetched_observes args (by simp [Crypto.HMACSHA256.X86_64.localBodies])
    decoded (by decide +kernel) a.pc (through.keeps_routine expand c.loaded (fun j hj => (c.text j hj).2.2))
    (fun j hj => (c.text j hj).2.2)
    (by rw [a.pc]; exact fetch_rights (fun j hj => ⟨(c.text j hj).1, (c.text j hj).2.1⟩) (by decide +kernel))
    a.live a.df a.count width apart
    (fun j hj => ⟨c.stack_canonical (srcIn j hj), c.readableStack _ (srcIn j hj)⟩)
    (fun j hj => ⟨c.canonicalBuffers _ (.inr (.inr (.inl (dstIn j hj)))), c.writableOutput _ (dstIn j hj)⟩)
  have before := copySteps_prefix args amount amount a.live a.df a.count width apart (Nat.le_refl _)
  have stopped : payload.regs.get .rcx = 0 := by simpa only [Nat.sub_self] using before.remaining
  have exit : copied = {payload with rip := payload.rip + 2#64} := copyByte_empty payload before.live stopped
  have copiedPC : copied.rip = routineAddress base expand + 0x1bd#64 := by
    rw [exit]
    change payload.rip + 2#64 = _
    rw [before.rip, a.pc, BitVec.add_assoc]
    rfl
  have copiedLive : copied.ms = none := by rw [exit]; exact before.live
  have copiedDF : copied.flags.df = false := by rw [exit]; exact (congrArg Flags.df before.flags).trans a.df
  have kept (r : GPR) (noA : r ≠ .rax) (noC : r ≠ .rcx) (noS : r ≠ .rsi) (noD : r ≠ .rdi) :
      copied.regs.get r = ready.regs.get r := by
    rw [exit]
    exact (before.otherRegs r noS noD noC).trans (a.kept r noA noC noS noD)
  have copiedSP : copied.regs.get .rsp = localStack s :=
    (kept _ (by decide) (by decide) (by decide) (by decide)).trans d.sp
  have unchanged (p : Val) (off : ¬ dest.Contains p) : copied.mem.read p = ready.mem.read p := by
    rw [exit, ← a.mem]
    exact before.frame p (by rw [a.destination]; exact caller_outside_delta dest destValid p off)
  have copyFrame : MemoryFrame dest.Contains (byteView ready.mem) (byteView copied.mem) := by
    intro p outside
    exact congrArg (fun v => some (none, v)) (unchanged p outside)
  have savedProgress (p : Val) (on : progress.Contains p) : ¬ dest.Contains p :=
    fun h => c.valid.stackOutput p ⟨c.stack_inside 800 8 (by decide) on, destInside h⟩
  have progressBase : progress.base = progressCell s := congrArg Region.base c.progress_slice
  have copiedProgress : loopProduced copied = BitVec.ofNat 64 (32 * i) := by
    rw [loopProduced, copiedSP, show localStack s + 96#64 = progressCell s from rfl, byteView_read64, ← progressBase]
    have h := copyFrame.read_word progress (c.slice_valid 800 8 (by decide)) savedProgress 0 (by change 8 ≤ 8; decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h.trans (by rw [progressBase, ← byteView_read64]; exact d.produced)
  have throughCopy := through.append copy
  have advance := step_loop_fetched copied copiedPC copiedLive copiedDF
    (throughCopy.keeps_routine expand c.loaded (fun j hj => (c.text j hj).2.2)) c.text
    (by rw [copiedSP]; exact c.progress_read) (by rw [copiedSP]; exact c.progress_write)
  have targetPC : copied.rip - 275#64 = routineAddress base expand + 0xaa#64 := by
    rw [copiedPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have effect := step_state_effect copied copiedLive (targetPC.symm ▸ (c.text 0xaa (by decide +kernel)).1)
  have finalStable (p : Val) (off : ¬ progress.Contains p) : out.mem.read p = copied.mem.read p := by
    change (stepped copied).mem.read p = _
    rw [effect, copiedSP, show localStack s + 96#64 = progress.base from progressBase.symm]
    exact store64_outside _ _ _ _ (caller_outside_delta progress (c.slice_valid 800 8 (by decide)) p off)
  have stackOff (p : Val) (off : ¬ b.stack.Contains p) : ¬ progress.Contains p :=
    fun h => off (c.stack_inside 800 8 (by decide) h)
  have outputOff (p : Val) (on : b.output.Contains p) : ¬ progress.Contains p :=
    fun h => c.valid.stackOutput p ⟨c.stack_inside 800 8 (by decide) h, on⟩
  have scratchOff (p : Val) (on : b.scratch.Contains p) : ¬ progress.Contains p :=
    fun h => c.valid.stackScratch p ⟨c.stack_inside 800 8 (by decide) h, on⟩
  have noCopy (p : Val) (on : b.stack.Contains p) : ¬ dest.Contains p :=
    fun h => c.valid.stackOutput p ⟨on, destInside h⟩
  have stableOutput (p : Val) (on : b.output.Contains p) : (byteView ready.mem).cells p = (byteView head.mem).cells p :=
    congrArg (fun v => some (none, v)) (d.outputStable p on)
  have newBytes (j : Fin amount) :
      (byteView copied.mem).read8 (dest.base + BitVec.ofNat 64 j.val) =
        (Hkdf.block prk.bytes info.bytes (i + 1))[j.val]!.toBitVec := by
    rw [byteView_read, exit]
    have h := before.bytes j.val j.isLt
    rw [a.destination, a.source, a.mem] at h
    exact h.trans (d.digest ⟨j.val, (j.isLt.trans_le amountBound).trans_le digestSize.ge⟩)
  have previousBytes (j : Fin (Hkdf.block prk.bytes info.bytes (i + 1)).size) :
      out.mem.read (localStack s + 64#64 + BitVec.ofNat 64 j.val) =
        (Hkdf.block prk.bytes info.bytes (i + 1))[j.val]!.toBitVec := by
    let p := localStack s + 64#64 + BitVec.ofNat 64 j.val
    have on : (regionSlice b.stack 768 32).Contains p := by
      change (regionSlice b.stack 768 32).Contains (localStack s + 64#64 + BitVec.ofNat 64 j.val)
      rw [← digestAddr]
      exact caller_region_contains_offset _ (c.slice_valid 768 32 (by decide)) _
        (j.isLt.trans_le digestSize.le)
    exact (finalStable p (fun h => regionSlices_disjoint _ 768 32 800 8 c.valid.stack (by decide)
      (c.stack_bytes.symm ▸ (by decide)) p ⟨on, h⟩)).trans
      ((unchanged p (noCopy p (c.stack_inside 768 32 (by decide) on))).trans (d.digest j))
  have outReg (r : GPR) (noCtr : r ≠ .r15) (noA : r ≠ .rax) (noC : r ≠ .rcx) (noS : r ≠ .rsi) (noD : r ≠ .rdi) :
      out.regs.get r = ready.regs.get r := by
    change (stepped copied).regs.get r = _
    rw [effect, Regs.get_set_ne _ _ _ _ noCtr.symm]
    exact kept r noA noC noS noD
  have header (off : Nat) (within : off + 8 ≤ 24) :
      out.mem.readSize .q (b.output.base + BitVec.ofNat 64 off) =
        head.mem.readSize .q (b.output.base + BitVec.ofNat 64 off) := by
    have last : MemoryFrame progress.Contains (byteView copied.mem) (byteView out.mem) := fun p away =>
      congrArg (fun v => some (none, v)) (finalStable p away)
    rw [byteView_read64, byteView_read64]
    exact (last.read_word b.output c.valid.output outputOff off (by have outputFits : 24 + length ≤ b.output.bytes := room.output; omega)).trans
      (output_header_stable c.valid room more stableOutput copyFrame off within)
  have saved (j : Fin 6) (counter : savedReg j ≠ .r15) : out.regs.get (savedReg j) = head.regs.get (savedReg j) :=
    (outReg _ counter ((by decide +kernel : ∀ k : Fin 6, savedReg k ≠ .rax) j)
      ((by decide +kernel : ∀ k : Fin 6, savedReg k ≠ .rcx) j)
      ((by decide +kernel : ∀ k : Fin 6, savedReg k ≠ .rsi) j)
      ((by decide +kernel : ∀ k : Fin 6, savedReg k ≠ .rdi) j)).trans (d.kept j)
  refine ⟨out, _, (step.append copy).append advance, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, previousBytes, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨copied, copiedPC, copiedSP, copiedLive, ?_⟩⟩⟩
  · rw [List.length_append, List.length_append]
    change 8 + (copyEvents _ _ _ amount).length + 3 ≤ 44
    simp only [copyEvents, List.length_map, List.length_range]
    omega
  · change (stepped copied).rip = _
    rw [effect]
    exact targetPC
  · exact (outReg _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans d.sp
  · change (stepped copied).ms = none
    rw [effect]
    exact copiedLive
  · change (stepped copied).flags.df = false
    rw [effect]
    simpa only [Flags.inc, Flags.add, Flags.fromResult] using copiedDF
  · exact (saved ⟨2, by decide⟩ (by decide)).trans inv.scratch
  · exact (saved ⟨3, by decide⟩ (by decide)).trans inv.output
  · exact (saved ⟨4, by decide⟩ (by decide)).trans inv.lengthValue
  · change (stepped copied).regs.get .r15 = _
    have value : ready.regs.get .r15 = BitVec.ofNat 64 (i + 1) :=
      (d.kept ⟨5, by decide⟩).trans inv.counter
    rw [effect, Regs.get_set_same, kept _ (by decide) (by decide) (by decide) (by decide), value,
      ← BitVec.ofNat_add]
  · exact (saved ⟨0, by decide⟩ (by decide)).trans inv.infoLength
  · change (stepped copied).mem.readSize .q (progressCell s) = _
    rw [effect, copiedSP, show localStack s + 96#64 = progressCell s from rfl, read64_write64, copiedProgress,
      ← BitVec.ofNat_add, Nat.mul_succ]
  · intro j
    have p : b.scratch.Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 j.val) := by
      have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.scratch _ (by have := j.isLt; omega)
    exact (finalStable _ (scratchOff _ p)).trans
      ((unchanged _ (fun h => c.valid.scratchOutput _ ⟨p, destInside h⟩)).trans (d.infoAt j))
  · intro j
    let p := localStack s + BitVec.ofNat 64 j.val
    have keyAddr : (regionSlice b.stack 704 64).base = localStack s := congrArg Region.base (c.stack_slice 704 64 (by decide))
    have on : (regionSlice b.stack 704 64).Contains p := by
      change (regionSlice b.stack 704 64).Contains (localStack s + BitVec.ofNat 64 j.val)
      rw [← keyAddr]
      exact caller_region_contains_offset _ (c.slice_valid 704 64 (by decide)) _ j.isLt
    exact (finalStable p (fun h => regionSlices_disjoint _ 704 64 800 8 c.valid.stack (by decide)
      (c.stack_bytes.symm ▸ (by decide)) p ⟨on, h⟩)).trans
      ((unchanged p (noCopy p (c.stack_inside 704 64 (by decide) on))).trans (d.keyAt j))
  · rw [byteView_read64]
    have last : MemoryFrame progress.Contains (byteView copied.mem) (byteView out.mem) := fun p away =>
      congrArg (fun v => some (none, v)) (finalStable p away)
    have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
    exact (last.read_word b.scratch c.valid.scratch scratchOff 8 (by omega)).trans
      ((copyFrame.read_word b.scratch c.valid.scratch (fun p on h => c.valid.scratchOutput p ⟨on, destInside h⟩)
        8 (by omega)).trans ((byteView_read64 _ _).symm.trans d.innerSize))
  · have same := header 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at same
    exact same.trans inv.outputSize
  · exact (header 8 (by decide)).trans inv.outputOffset
  · exact (header 16 (by decide)).trans inv.outputCount
  · intro j
    have prefixSize : (hkdfPrefix prk.bytes info.bytes length (i + 1)).size ≤ length :=
      (hkdfPrefix_size _ _ _ _).le.trans (Nat.min_le_left _ _)
    have fit : j.val < length := j.isLt.trans_le prefixSize
    have p : b.output.Contains (b.output.base + 24#64 + BitVec.ofNat 64 j.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.output _ (by have outputFits : 24 + length ≤ b.output.bytes := room.output; omega)
    exact (finalStable _ (outputOff _ p)).trans
      (append_output_bytes c.valid room more inv.outputAt stableOutput copyFrame newBytes j)
  · intro p on
    have h : (regionSlice b.stack 808 48).Contains p := c.saved_slice ▸ on
    exact (finalStable p (fun x => regionSlices_disjoint _ 800 8 808 48 c.valid.stack (by decide)
      (c.stack_bytes.symm ▸ (by decide)) p ⟨x, h⟩)).trans ((unchanged p (noCopy p (c.saved_inside p on))).trans (d.spills p on))
  · intro p offStack offScratch offOutput
    exact (finalStable p (stackOff p offStack)).trans
      ((unchanged p (fun h => offOutput (destWritten h))).trans (d.frame p offStack offScratch offOutput))
  · rw [a.pc, a.source, a.destination]

end Crypto.HKDFSHA256.X86_64
