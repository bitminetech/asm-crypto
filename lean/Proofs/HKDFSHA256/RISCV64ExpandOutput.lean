import Proofs.HKDFSHA256.RISCV64ExpandOutputSetup
import Proofs.HMACSHA256.RISCV64CopyExecution

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset)
open Crypto.HMACSHA256.RISCV64 (routineAddress ProgramExecution runOpsEvents complete_copy copy_payload_fetched
  copyPayloadEvents copyWidth routine_readonly_of_exec)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

structure OutputTrace (base : Addr) (b : ExpandBuffers) (s ready : CPU) (length iteration : Nat)
    (events : List (List Access)) where
  copier : CPU
  caller : CPU
  setup : List (List Access)
  arguments : OutputSetup base b s ready copier length iteration setup
  endPC : caller.pc = routineAddress base expand + 0x1c2#64
  shape : events = (setup ++ copyPayloadEvents (routineAddress base expand + 0x198#64)
    (localStack s + 64#64) (blockOutputSlice b length iteration).base (min (length - 32 * iteration) 32)) ++
    runOpsEvents stepCode caller

theorem ExpandCall.copy_output {base s b prk info length iteration head ready events}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events ready) (inv : LoopInvariant base b s head prk info length iteration)
    (d : DigestReady base b s head ready prk info length iteration) (more : iteration < hkdfBlockCount length) :
    ∃ out obs, ProgramExecution base ready obs out ∧ obs.length ≤ 96 ∧
      LoopInvariant base b s out prk info length (iteration + 1) ∧
      Nonempty (OutputTrace base b s ready length iteration obs) := by
  let progress := 32 * iteration
  let amount := min (length - progress) 32
  let target := blockOutputSlice b length iteration
  let digest := regionSlice b.stack 784 32
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have bound : amount ≤ 32 := Nat.min_le_right _ _
  have outputRoom : 24 + length ≤ b.output.bytes := room.output
  have targetFit : 24 + progress + amount ≤ b.output.bytes := output_slice_fits room more
  have available : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  have targetValid : target.Valid := regionSlice_valid _ _ _ c.valid.output targetFit
  have targetIn (p : Addr) : target.Contains p → b.output.Contains p :=
    regionSlice_inside _ _ _ c.valid.output targetFit p
  have digestValid : digest.Valid := regionSlice_valid _ _ _ c.valid.stack (by omega)
  have digestAddr : digest.base = localStack s + 64#64 := congrArg Region.base (c.local_region 64 32)
  obtain ⟨args, setup, setupRun, setupSteps, position⟩ := c.setup_output room prior inv d more
  have throughSetup := prior.append setupRun
  have separate (i : Nat) (less : i < amount) :
      amount ≤ (args.reg 30#5 + BitVec.ofNat 64 i - args.reg 29#5).toNat := by
    rw [position.source, position.destination, ← digestAddr]
    apply caller_outside_delta target targetValid
    intro hit
    exact c.valid.stackOutput _ ⟨c.stack_slice_inside 784 32 (by decide) _
      (caller_region_contains_offset digest digestValid i (show i < 32 from less.trans_le bound)), targetIn _ hit⟩
  have sourceAlign : (localStack s + 64#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.local_alignment]
    decide
  have destAlign : target.base.toNat % 8 = 0 := by
    change (b.output.base + BitVec.ofNat 64 (24 + 32 * iteration)).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.outputAligned,
      BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    omega
  have read : args.mem.canRead (args.reg 30#5) 32 = true := by
    rw [position.source]
    exact (throughSetup.permissions _ _).2 (c.local_grants 64 32 (by decide)).1
  have write : args.mem.canWrite (args.reg 29#5) amount = true := by
    rw [position.destination]
    exact write_subrange (((throughSetup.permissions _ _).1).trans c.outputWrite) targetFit
  have data (words : Bool) (off : Nat) (fits : off + (copyWidth words).bytes ≤ amount)
      (aligned : off % (copyWidth words).bytes = 0) :
      (Access.read (args.reg 30#5 + BitVec.ofNat 64 off) (copyWidth words)).permitted args.mem = true ∧
      (Access.write (args.reg 29#5 + BitVec.ofNat 64 off) (copyWidth words)).permitted args.mem = true := by
    have use : off + (copyWidth words).bytes ≤ 32 := fits.trans bound
    have source : (args.reg 30#5).toNat % (copyWidth words).bytes = 0 := by
      cases words
      · exact Nat.mod_one _
      · exact position.source.symm ▸ sourceAlign
    have dest : (args.reg 29#5).toNat % (copyWidth words).bytes = 0 := by
      cases words
      · exact Nat.mod_one _
      · exact position.destination.symm ▸ destAlign
    exact ⟨InRegion.permitted_read ⟨off, use, aligned, rfl⟩ source read,
      InRegion.permitted_write ⟨off, fits, aligned, rfl⟩ dest write⟩
  obtain ⟨tail, copied, words, bytes, endPC, _, payload, frame, registers⟩ :=
    complete_copy .hkdfOutput args amount position.count (by omega) separate
  have code := c.code.preserved throughSetup
  obtain ⟨observed, copyRun, copySteps, trace⟩ := copy_payload_fetched .hkdfOutput base args tail copied amount
    position.pc code.loaded (routine_readonly_of_exec code.executable) code.aligned code.executable
    position.count (by omega) separate data words bytes
  have copyPC : copied.pc = routineAddress base expand + 0x1c2#64 := by
    rw [endPC, position.pc, BitVec.add_assoc]
    rfl
  have counter := step_fetched base copied copyPC (c.code.preserved (throughSetup.append copyRun))
  let out := stepState copied
  have pc : out.pc = routineAddress base expand + 0xd2#64 := by
    change copied.pc - 240#64 = _
    rw [copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have keep (r : Reg) (no5 : r ≠ 5) (no6 : r ≠ 6) (no29 : r ≠ 29) (no30 : r ≠ 30) (no31 : r ≠ 31) :
      copied.reg r = ready.reg r :=
    (registers r no6 no29 no30 no31).trans (position.kept r no5 no6 no29 no30)
  have reg (r : Reg) (no5 : r ≠ 5) (no6 : r ≠ 6) (no29 : r ≠ 29) (no30 : r ≠ 30) (no31 : r ≠ 31)
      (no22 : r ≠ 22) (no24 : r ≠ 24) : out.reg r = ready.reg r := by
    by_cases z : r = 0
    · subst r
      rw [reg_zero, reg_zero]
    · change (((copied.put 24 (copied.reg 24#5 + 32#64)).put 22 (copied.reg 22#5 + 1#64))).reg r = _
      simp only [reg_put, if_neg no22, if_neg no24, if_neg z]
      exact keep r no5 no6 no29 no30 no31
  have done : out.reg 24#5 = BitVec.ofNat 64 (32 * (iteration + 1)) := by
    have k := (keep 24#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨5, by decide⟩).trans inv.produced)
    change ((((copied.put 24 (copied.reg 24#5 + 32#64)).put 22 (copied.reg 22#5 + 1#64)))).reg 24#5 = _
    simp (config := {decide := true}) only [reg_put, if_false, if_true, k, Nat.mul_succ, BitVec.ofNat_add]
  have stepCount : out.reg 22#5 = BitVec.ofNat 64 (iteration + 1 + 1) := by
    have k := (keep 22#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨3, by decide⟩).trans inv.counter)
    change ((((copied.put 24 (copied.reg 24#5 + 32#64)).put 22 (copied.reg 22#5 + 1#64)))).reg 22#5 = _
    simp (config := {decide := true}) only [reg_put, if_false, if_true, k, BitVec.ofNat_add]
  have after : MemoryFrame target.Contains ready.mem out.mem := by
    intro p off
    change copied.mem.cells p = ready.mem.cells p
    rw [← position.memory]
    exact frame p (by rw [position.destination]; exact caller_outside_delta target targetValid _ off)
  have new (i : Fin amount) :
      out.mem.read8 (target.base + BitVec.ofNat 64 i.val) = (Hkdf.block prk.bytes info.bytes (iteration + 1))[i.val]!.toBitVec := by
    have atByte := payload i.val i.isLt
    rw [position.source, position.destination, position.memory] at atByte
    have lim : i.val < (Hkdf.block prk.bytes info.bytes (iteration + 1)).size := by
      change i.val < (Hmac.hmac prk.bytes _).size
      rw [Hmac.hmac_size]
      exact i.isLt.trans_le bound
    exact atByte.trans (d.digest ⟨i.val, lim⟩)
  have stackStable (p : Addr) (on : b.stack.Contains p) : ¬ target.Contains p :=
    fun h => c.valid.stackOutput p ⟨on, targetIn p h⟩
  have scratchStable (p : Addr) (on : b.scratch.Contains p) : ¬ target.Contains p :=
    fun h => c.valid.scratchOutput p ⟨on, targetIn p h⟩
  have header := output_header_stable c.valid room more d.outputStable after
  have clean := append_output_bytes c.valid room more inv.outputAt d.outputStable after new
  have tailSteps : (runOpsEvents stepCode copied).length = 3 := rfl
  refine ⟨out, _, (setupRun.append copyRun).append counter, ?_, ⟨pc, ?_, ?_, ?_, ?_, stepCount, ?_, done, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, clean, ?_, ?_, ?_, ?_⟩, ⟨⟨args, copied, setup, position, copyPC, ?_⟩⟩⟩
  rotate_left 1
  · exact (reg 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans d.sp
  · exact (reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨0, by decide⟩).trans inv.scratch)
  · exact (reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨1, by decide⟩).trans inv.output)
  · exact (reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨2, by decide⟩).trans inv.lengthValue)
  · exact (reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨4, by decide⟩).trans inv.infoLength)
  · exact (reg 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨6, by decide⟩).trans inv.outputPtr)
  · exact (reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((d.kept ⟨7, by decide⟩).trans inv.ipad)
  · intro i
    apply Eq.trans (after.read8 (scratchStable _ ?_)) (d.infoAt i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.valid.scratch _ (by have := i.isLt; omega)
  · intro i
    exact (after.read8 (stackStable _ (c.local_contains _ (by have := i.isLt; omega)))).trans (d.keyAt i)
  · intro i
    apply Eq.trans (after.read8 (stackStable _ ?_)) (d.digest i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have size : (Hkdf.block prk.bytes info.bytes (iteration + 1)).size = 32 := Hmac.hmac_size _ _
    have hi : i.val < 32 := i.isLt.trans_le size.le
    exact c.local_contains _ (by omega)
  · intro prev same
    have eq : prev = iteration := by omega
    subst prev
    let source := regionSlice b.scratch 8 (b.scratch.bytes - 8)
    have valid : source.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
    have fit : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by omega
    exact d.scratchInner.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (Nat.le_refl _) valid
      (fun p on => after p (scratchStable p (regionSlice_inside _ _ _ c.valid.scratch fit p on)))
  · exact (after.read_word b.scratch c.valid.scratch scratchStable 8 (by omega)).trans d.innerSize
  · have same := header 0 (by decide)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at same
    exact same.trans inv.outputSize
  · exact (header 8 (by decide)).trans inv.outputOffset
  · exact (header 16 (by decide)).trans inv.outputCount
  · intro p on
    exact (after p (stackStable p (c.saved_inside p on))).trans (d.spills p on)
  · intro p offStack offScratch offOutput
    have onWrite : target.Contains p → (expandOutputWritten b length).Contains p :=
      regionSlice_subset _ (24 + progress) amount 8 (16 + length) c.valid.output (by omega)
        (by have h := Nat.min_le_left (length - progress) 32; have := (hkdfMoreBlocks length iteration).mpr more; omega)
        (by omega) p
    exact (after p (fun h => offOutput (onWrite h))).trans (d.frame p offStack offScratch offOutput)
  · apply d.platform.trans
    intro r hr
    rcases hr with rfl | rfl <;>
      exact reg _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro zero
    have none : hkdfBlockCount length = 0 := by simp [zero, hkdfBlockCount]
    omega
  · rw [trace, position.pc, position.source, position.destination]
  · rw [List.length_append, List.length_append, tailSteps, copySteps]
    have hi : amount / 8 ≤ 4 := by omega
    have small := Nat.mod_lt amount (by decide : 0 < 8)
    omega

end Crypto.HKDFSHA256.RISCV64
