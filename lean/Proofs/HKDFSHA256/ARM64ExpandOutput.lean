import Proofs.HKDFSHA256.ARM64ExpandPrepare
import Proofs.HKDFSHA256.ARM64ExpandFinish

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (appended_bytes regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress copyRoutine copyOffset copySource
  copyDestination copyCount copy_payload copyWidth frameMem read64_eq_of_cells rangeEvents copyPayloadEvents)
open EthLib.Cryptography.Hash

open Crypto.HMACSHA256.ARM64 (GrantsPreserved localBodies copy_payload_routine CopyCompatible)

set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

/-- Values at the start of the output copy. The finishing helper has
returned the complete next digest even when only a prefix will be used. -/
structure DigestReady (base : Addr) (b : ExpandBuffers) (s head now : Arm64.State)
    (prk info : ByteList) (length iteration : Nat) : Prop where
  pc : now.pc = routineAddress base expand + 0x190#64
  sp : now.sp = localStack s
  live : now.status = .Running
  beforeBlock : LoopInvariant base b s head prk info length iteration
  regs : LoopRegisters head now
  infoAt : ∀ i : Fin info.bytes.size, now.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  keyAt : ∀ i : Fin 64, now.mem.read8 (localStack s + 96#64 + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  digest : ∀ i : Fin (Hkdf.block prk.bytes info.bytes (iteration + 1)).size,
    now.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val) =
      (Hkdf.block prk.bytes info.bytes (iteration + 1))[i.val]!.toBitVec
  innerSize : now.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  unchangedOutput : ∀ p, b.output.Contains p → now.mem.cells p = head.mem.cells p
  spills : ∀ p, (savedFrame s).Contains p → now.mem.cells p = (frameMem s 192#64).cells p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → now.mem.cells p = s.mem.cells p
  scratchInner : Crypto.HMACSHA256.EncodedByteList now.mem (b.scratch.base + 8#64)
    (hkdfBlockInner prk info iteration b.scratch.bytes)

private theorem bitvec_sub_length (length produced : Nat) (fits : produced ≤ length)
    (lengthBound : length < 2 ^ 64) :
    (BitVec.ofNat 64 length - BitVec.ofNat 64 produced).toNat = length - produced := by
  have bound : produced < 2 ^ 64 := Nat.lt_of_le_of_lt fits lengthBound
  rw [BitVec.ofNat_sub_ofNat_of_le length produced bound fits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem digest_bound (prk info : ByteArray) (iteration : Nat) :
    (Hkdf.block prk info (iteration + 1)).size = 32 := Hmac.hmac_size _ _

structure OutputObservations (base : Addr) (b : ExpandBuffers) (s ready : Arm64.State)
    (length iteration : Nat) (obs : List InstructionObservation) where
  copied : Arm64.State
  copiedPC : copied.pc = routineAddress base expand + 0x1d4#64
  copiedSP : copied.sp = localStack s
  copiedLive : copied.status = .Running
  shape : obs = (rangeEvents expand 0x190 6 ready ++
    copyPayloadEvents (routineAddress base expand + 0x1a8#64) (localStack s)
      (localStack s + 160#64) (b.output.base + BitVec.ofNat 64 (24 + 32 * iteration))
      (min (length - 32 * iteration) 32)) ++ rangeEvents expand 0x1d4 3 copied

theorem ExpandLocalMemory.copy_output {base s b prk info length iteration head ready code}
    (c : ExpandLocalMemory base s b prk info length code) (room : ExpandRoom b info length)
    (grants : GrantsPreserved s.mem ready.mem)
    (loaded : (expandProgram base).CodeLoaded ready.mem) (d : DigestReady base b s head ready prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProfileExpandLocal base ready obs out ∧ obs.length ≤ 80 ∧
      LoopInvariant base b s out prk info length (iteration + 1) ∧
      Nonempty (OutputObservations base b s ready length iteration obs) := by
  let progress := 32 * iteration
  let amount := min (length - progress) 32
  let payload := regionSlice b.output (24 + progress) amount
  let copier := outputCopyArguments ready
  have little : progress < length := (hkdfMoreBlocks length iteration).mpr more
  have countBound := hkdfBlockCount_bound length room.lengthBound
  have lengthBound : length ≤ 8160 := room.lengthBound
  have amountBound : amount ≤ 32 := Nat.min_le_right _ _
  have outputRoom : 24 + length ≤ b.output.bytes := room.output
  have amountFits : progress + amount ≤ length := by
    have h : amount ≤ length - progress := Nat.min_le_left _ _
    omega
  have payloadFits : 24 + progress + amount ≤ b.output.bytes := by omega
  have valid : payload.Valid := regionSlice_valid _ _ _ c.valid.output payloadFits
  have inOutput (p : Addr) : payload.Contains p → b.output.Contains p :=
    regionSlice_inside _ _ _ c.valid.output payloadFits p
  have publicLength : ready.readReg64 .x23 = BitVec.ofNat 64 length :=
    (d.regs ⟨4, by decide⟩).trans d.beforeBlock.parameters.length
  have completed : ready.readReg64 .x26 = BitVec.ofNat 64 progress :=
    (d.regs ⟨7, by decide⟩).trans d.beforeBlock.produced
  have outputPtr : ready.readReg64 .x27 = b.output.base + 24#64 :=
    (d.regs ⟨8, by decide⟩).trans d.beforeBlock.outputPtr
  have setup := profile_expand_range d.pc (by decide) loaded
    (by decide +kernel) (expand_output_copy_arguments ready) d.live
  have through := grants.trans setup.1.entry_grants
  have position : copier.pc = routineAddress base (copyRoutine .hkdfOutput) + BitVec.ofNat 64 (copyOffset .hkdfOutput true) := by
    change ready.pc + 24#64 = routineAddress base expand + 0x1a8#64
    rw [d.pc, BitVec.add_assoc]
    rfl
  have src : copier.readReg64 (copySource .hkdfOutput) = localStack s + 160#64 := by
    change ready.sp + 160#64 = _
    rw [d.sp]
  have dst : copier.readReg64 (copyDestination .hkdfOutput) = payload.base := by
    change ready.readReg64 .x27 + ready.readReg64 .x26 = b.output.base + BitVec.ofNat 64 (24 + progress)
    rw [outputPtr, completed, BitVec.ofNat_add, BitVec.add_assoc]
  have desired : copier.readReg64 (copyCount .hkdfOutput) = BitVec.ofNat 64 amount := by
    change (if (ready.readReg64 .x23 - ready.readReg64 .x26).toNat < 32 then
      ready.readReg64 .x23 - ready.readReg64 .x26 else 32#64) = _
    rw [publicLength, completed, bitvec_sub_length length progress little.le (by omega)]
    by_cases small : length - progress < 32
    · rw [if_pos small, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) little.le]
      simp [amount, Nat.min_eq_left small.le]
    · simp [small, amount, Nat.min_eq_right (Nat.le_of_not_gt small)]
  let readyDigest := copier
  obtain ⟨copied, copyRun, copyCounted, nextPC, _, bytes, frame, registers, nonmem, _, _⟩ :=
    copy_payload_routine .hkdfOutput expand (routineAddress base expand) (CopyCompatible.refl .hkdfOutput)
      readyDigest amount position (setup.1.keeps_code loaded) d.live
      desired (by omega)
      (by
        intro i hi
        rw [src, dst]
        apply caller_outside_delta payload valid
        intro inside
        have stackByte : b.stack.Contains (localStack s + 160#64 + BitVec.ofNat 64 i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact c.local_contains _ (by omega)
        exact c.valid.stackOutput _ ⟨stackByte, inOutput _ inside⟩)
      (by
        intro w i fits
        rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact through.read _ _ (c.local_read _ _ (by omega)))
      (by
        intro w i fits
        rw [dst, through.write]
        change s.mem.canWrite (b.output.base + BitVec.ofNat 64 (24 + progress) + BitVec.ofNat 64 i) _ = true
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_write _ b.output c.valid.output c.outputWrite _ _ (by omega))
  have copyPC : copied.pc = routineAddress base expand + 0x1d4#64 := by
    rw [nextPC, position]
    change routineAddress base expand + 0x1a8#64 + 44#64 = _
    rw [BitVec.add_assoc]
    rfl
  have sameSP : copied.sp = localStack s := (congrArg Arm64.State.sp nonmem).trans d.sp
  have alive : copied.status = .Running := (congrArg Arm64.State.status nonmem).trans d.live
  have recorded := copyRun.keeps_code (setup.1.keeps_code loaded)
  let out := stepCounter copied
  have returned := profile_expand_range copyPC (by decide) recorded
    (by decide +kernel) (expand_step_counter copied) alive
  have next : out.pc = routineAddress base expand + 0xe8#64 := by
    change copied.pc - 236#64 = _
    rw [copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have afterFrame : MemoryFrame payload.Contains ready.mem out.mem := by
    intro p off
    change copied.mem.cells p = _
    exact frame p (by rw [dst]; exact caller_outside_delta payload valid p off)
  have regsCopy : LoopRegisters ready copied := by
    intro i
    have r := congrFun registers ⟨1 + i.val, by have := i.isLt; omega⟩
    have eq : 18 + (1 + i.val) = 19 + i.val := by omega
    change copied.readReg64 (.gpr (BitVec.ofNat 5 (18 + (1 + i.val)))) =
      copier.readReg64 (.gpr (BitVec.ofNat 5 (18 + (1 + i.val)))) at r
    rw [eq] at r
    apply r.trans
    have distinct (reg : Nat) (small : reg < 19 ∨ reg = 31) :
        BitVec.ofNat 5 (19 + i.val) ≠ BitVec.ofNat 5 reg := by
      intro hit
      have cmp := congrArg BitVec.toNat hit
      have hi := i.isLt
      have hreg : reg < 2 ^ 5 := by rcases small with l | h <;> omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 + i.val < 2 ^ 5), Nat.mod_eq_of_lt hreg] at cmp
      rcases small with h | h <;> omega
    simp [copier, outputCopyArguments, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x10,
      distinct 6 (.inl (by decide)), distinct 7 (.inl (by decide)), distinct 8 (.inl (by decide)),
      distinct 10 (.inl (by decide)), distinct 31 (.inr rfl)]
  have registers := d.regs.trans regsCopy
  have reg (r : BitVec 5) (not24 : r ≠ 24#5) (not26 : r ≠ 26#5) (not31 : r ≠ 31#5) :
      out.readReg64 (.gpr r) = copied.readReg64 (.gpr r) := by
    simp [out, stepCounter, Arm64.Reg.x24, Arm64.Reg.x26, not24, not26, not31]
  have params : ExpandParameters b out length :=
    ⟨(reg 19#5 (by decide) (by decide) (by decide)).trans ((registers ⟨0, by decide⟩).trans d.beforeBlock.parameters.prk),
      (reg 20#5 (by decide) (by decide) (by decide)).trans ((registers ⟨1, by decide⟩).trans d.beforeBlock.parameters.info),
      (reg 21#5 (by decide) (by decide) (by decide)).trans ((registers ⟨2, by decide⟩).trans d.beforeBlock.parameters.scratch),
      (reg 22#5 (by decide) (by decide) (by decide)).trans ((registers ⟨3, by decide⟩).trans d.beforeBlock.parameters.output),
      (reg 23#5 (by decide) (by decide) (by decide)).trans ((registers ⟨4, by decide⟩).trans d.beforeBlock.parameters.length)⟩
  have stepRegs : out.readReg64 .x24 = BitVec.ofNat 64 (iteration + 1 + 1) ∧
      out.readReg64 .x26 = BitVec.ofNat 64 (32 * (iteration + 1)) := by
    have count : copied.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (iteration + 1) :=
      (registers ⟨5, by decide⟩).trans d.beforeBlock.counter
    have done : copied.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (32 * iteration) :=
      (registers ⟨7, by decide⟩).trans d.beforeBlock.produced
    simp (config := {decide := true}) [out, stepCounter, Arm64.Reg.x24, Arm64.Reg.x26,
      count, done, BitVec.ofNat_add, Nat.mul_succ]
  have avoidsStack (p : Addr) (inStack : b.stack.Contains p) : ¬ payload.Contains p :=
    fun inside => c.valid.stackOutput p ⟨inStack, inOutput p inside⟩
  have avoidsScratch (p : Addr) (inScratch : b.scratch.Contains p) : ¬ payload.Contains p :=
    fun inside => c.valid.scratchOutput p ⟨inScratch, inOutput p inside⟩
  have keepsHeader (off : Nat) (bounded : off + 8 ≤ 24) :
      out.mem.read64 (b.output.base + BitVec.ofNat 64 off) =
        head.mem.read64 (b.output.base + BitVec.ofNat 64 off) := by
    have headerValid := regionSlice_valid b.output 0 24 c.valid.output (by omega)
    have different := regionSlices_disjoint b.output 0 24 (24 + progress) amount c.valid.output (by omega) payloadFits
    have keep := afterFrame.read_word (regionSlice b.output 0 24) headerValid
      (fun p header inside => different p ⟨header, inside⟩) off bounded
    rw [show (regionSlice b.output 0 24).base = b.output.base from by simp [regionSlice]] at keep
    refine keep.trans (read64_eq_of_cells _ ?_)
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact d.unchangedOutput _ (caller_region_contains_offset _ c.valid.output _ (by have := i.isLt; omega))
  have haveOutput : ∀ i : Fin (hkdfPrefix prk.bytes info.bytes length (iteration + 1)).size,
      out.mem.read8 (b.output.base + 24#64 + BitVec.ofNat 64 i.val) =
        (hkdfPrefix prk.bytes info.bytes length (iteration + 1))[i.val]!.toBitVec := by
    intro i
    let older := hkdfPrefix prk.bytes info.bytes length iteration
    let digest := Hkdf.block prk.bytes info.bytes (iteration + 1)
    have oldSize : older.size = progress := by
      simp [older, progress, Nat.min_eq_right little.le]
    have appended : hkdfPrefix prk.bytes info.bytes length (iteration + 1) = older ++ digest.extract 0 amount :=
      hkdfPrefix_step _ _ _ _
    have freshCount : (digest.extract 0 amount).size = amount := by
      rw [ByteArray.size_extract, digest_bound]
      simpa using amountBound
    have throughAppend : i.val < (older ++ digest.extract 0 amount).size := by
      rw [← appended]
      exact i.isLt
    apply Eq.trans _ (congrArg (fun a : ByteArray => a[i.val]!.toBitVec) appended).symm
    apply appended_bytes out.mem (b.output.base + 24#64) older _ _ _ ⟨i.val, throughAppend⟩
    · intro k
      have early : k.val < progress := oldSize ▸ k.isLt
      have loc : b.output.Contains (b.output.base + 24#64 + BitVec.ofNat 64 k.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ c.valid.output _ (by omega)
      have off : ¬ payload.Contains (b.output.base + 24#64 + BitVec.ofNat 64 k.val) := by
        intro hit
        have other : (regionSlice b.output 24 progress).Contains (b.output.base + 24#64 + BitVec.ofNat 64 k.val) :=
          caller_region_contains_offset _ (regionSlice_valid _ _ _ c.valid.output (by omega)) _ early
        exact regionSlices_disjoint _ _ _ _ _ c.valid.output (by omega : 24 + progress ≤ 24 + progress) payloadFits _ ⟨other, hit⟩
      rw [afterFrame.read8 off, read8_of_cell _ (d.unchangedOutput _ loc)]
      exact d.beforeBlock.outputAt k
    · intro k
      let j := k.val
      have jFit : j < amount := freshCount ▸ k.isLt
      have copiedByte := bytes j jFit
      rw [src, dst] at copiedByte
      have address : payload.base = b.output.base + 24#64 + BitVec.ofNat 64 older.size := by
        simp only [payload, regionSlice, oldSize, BitVec.ofNat_add, BitVec.add_assoc]
      have size : j < digest.size := by rw [digest_bound]; omega
      have correct := d.digest ⟨j, size⟩
      rw [← address]
      exact copiedByte.trans (correct.trans (by
        change digest[j]!.toBitVec = (digest.extract 0 amount)[j]!.toBitVec
        rw [getElem!_pos (digest.extract 0 amount) j k.isLt, ByteArray.getElem_extract,
          getElem!_pos digest j size]
        simp only [Nat.zero_add]))
  refine ⟨out, _, (setup.1.append copyRun).append returned.1, ?_, ⟨next, sameSP, alive, params,
    stepRegs.1, (reg 25#5 (by decide) (by decide) (by decide)).trans
      ((registers ⟨6, by decide⟩).trans d.beforeBlock.infoLength),
    stepRegs.2, (reg 27#5 (by decide) (by decide) (by decide)).trans
      ((registers ⟨8, by decide⟩).trans d.beforeBlock.outputPtr),
    (reg 28#5 (by decide) (by decide) (by decide)).trans ((registers ⟨9, by decide⟩).trans d.beforeBlock.ipad),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, haveOutput, ?_, ?_, ?_, ?_⟩, ⟨⟨copied, copyPC, sameSP, alive, ?_⟩⟩⟩
  rotate_left 12
  · have place : copier.pc = routineAddress base expand + 0x1a8#64 := position
    rw [place, show copier.sp = localStack s from d.sp, src, dst]
    rfl
  · rw [List.length_append, List.length_append, setup.2, copyCounted, returned.2]
    omega
  · intro i
    have h : b.scratch.Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have room' : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
      exact caller_region_contains_offset _ c.valid.scratch _ (by have := i.isLt; omega)
    exact (afterFrame.read8 (avoidsScratch _ h)).trans (d.infoAt i)
  · intro i
    have h : b.stack.Contains (localStack s + 96#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact c.local_contains _ (by have := i.isLt; omega)
    exact (afterFrame.read8 (avoidsStack _ h)).trans (d.keyAt i)
  · intro i
    have h : b.stack.Contains (localStack s + 160#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have size : i.val < 32 := (digest_bound prk.bytes info.bytes iteration) ▸ i.isLt
      exact c.local_contains _ (by omega)
    exact (afterFrame.read8 (avoidsStack _ h)).trans (d.digest i)
  · apply Eq.trans _ d.innerSize
    apply afterFrame.read_word b.scratch c.valid.scratch avoidsScratch 8
    have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
    omega
  · have size := keepsHeader 0 (by decide)
    simp only [BitVec.add_zero] at size
    exact size.trans d.beforeBlock.outputSize
  · exact (keepsHeader 8 (by decide)).trans d.beforeBlock.outputOffset
  · exact (keepsHeader 16 (by decide)).trans d.beforeBlock.outputCount
  · intro p valid
    exact (afterFrame p (avoidsStack p (c.saved_inside p valid))).trans (d.spills p valid)
  · intro p offStack offScratch offOutput
    exact (afterFrame p (fun hit => offOutput
      (regionSlice_subset _ (24 + progress) amount 8 (16 + length) c.valid.output (by omega)
        (by omega) (by omega) p hit))).trans (d.frame p offStack offScratch offOutput)
  · intro prev same
    have eq : iteration = prev := by omega
    subst prev
    have enough : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
    have span : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by omega
    apply d.scratchInner.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _)
      (regionSlice_valid _ _ _ c.valid.scratch span)
    intro p hit
    exact afterFrame p (avoidsScratch p (regionSlice_inside _ _ _ c.valid.scratch span p hit))
  · intro impossible
    omega

theorem ExpandCall.copy_output {base s b prk info length iteration head ready events}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base s events ready) (d : DigestReady base b s head ready prk info length iteration)
    (more : iteration < hkdfBlockCount length) :
    ∃ out obs, LinkedExecution base ready obs out ∧ obs.length ≤ 80 ∧
      LoopInvariant base b s out prk info length (iteration + 1) ∧
      Nonempty (OutputObservations base b s ready length iteration obs) := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.copy_output room prior.grants (prior.keeps_code _ c.executable) d more
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
