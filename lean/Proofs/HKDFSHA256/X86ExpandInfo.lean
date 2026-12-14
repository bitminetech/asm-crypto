import Proofs.HKDFSHA256.X86ExpandInfoCode
import Proofs.HKDFSHA256.X86ExpandKey

namespace Crypto.HKDFSHA256.X86_64

open X86 Crypto.X86_64 Crypto.Reference Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.X86_64 (routineAddress LinkedExecution ReadWord copyByte copySteps copyEvents copySteps_prefix
  copyByte_empty rangeEvents linked_copy_fetched_observes fetch_rights enteredFrame)

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

structure InfoResult (base : Val) (b : ExpandBuffers) (s out : Cpu) (prk info : ByteList) (length : Nat) : Prop where
  pc : out.rip = routineAddress base expand + 0x82#64
  sp : out.regs.get .rsp = localStack s
  live : out.ms = none
  df : out.flags.df = false
  scratch : out.regs.get .r12 = b.scratch.base
  output : out.regs.get .r13 = b.output.base
  lengthValue : out.regs.get .r14 = BitVec.ofNat 64 length
  infoCount : out.regs.get .rbx = BitVec.ofNat 64 info.bytes.size
  keyAt : ∀ i : Fin 64, out.mem.read (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  infoAt : ∀ i : Fin info.bytes.size, out.mem.read (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  spills : ∀ p, (savedFrame s).Contains p → out.mem.read p = (enteredFrame .hkdfExpand s).mem.read p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (regionSlice b.scratch 128 info.bytes.size).Contains p →
    out.mem.read p = s.mem.read p

theorem ExpandLocalCall.copy_info {base au s b prk info length ready events pre}
    (c : ExpandLocalCall base au s b prk info length extra textRegion) (room : 129 + info.bytes.size ≤ b.scratch.bytes)
    (loadedAt : expand.Loaded (routineAddress base expand) pre.mem.read)
    (prior : LinkedExecution base au pre events ready) (keyed : KeyResult base b s ready prk info length) :
    ∃ out obs, LinkedExecution base au ready obs out ∧
      obs = rangeEvents infoCode ready ++ copyEvents (routineAddress base expand + 0x80#64)
        (b.info.base + BitVec.ofNat 64 info.offset) (b.scratch.base + 128#64) info.bytes.size ∧
      InfoResult base b s out prk info length := by
  let dest := regionSlice b.scratch 128 info.bytes.size
  let args := infoCopyState ready
  let copied := copySteps args info.bytes.size
  let out := copySteps args (info.bytes.size + 1)
  have infoBound : info.bytes.size < 2 ^ 64 := by have := c.data.infoLength; omega
  have serialization : EncodedByteList (byteView ready.mem) b.info.base info := by
    apply c.data.infoBytes.preserved c.data.infoLayout c.data.infoFits c.valid.info
    intro p on
    exact congrArg (fun v => some (none, v))
      (keyed.frame p (fun h => c.valid.stackInput.2.1 p ⟨h, on⟩))
  have msgIndex (i : Nat) (near : i ≤ info.bytes.size) : info.offset + i ≤ b.info.bytes := by
    have h := c.data.infoLayout.2.2.2
    have off := c.data.infoLayout.2.2.1
    have fits := c.data.infoFits
    omega
  have readOffset : ReadWord au (ready.regs.get .rbp + 8#64) := by
    rw [keyed.infoPtr]
    intro i hi
    have h := c.data.infoLayout.1
    have off := c.data.infoLayout.2.2.1
    have fits := c.data.infoFits
    have on : b.info.Contains (b.info.base + 8#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.info _ (by first | decide | omega)
    exact ⟨c.canonicalBuffers _ (.inl (.inr (.inr (.inl on)))), c.readableInfo _ on⟩
  have setup := info_fetched ready keyed.pc keyed.live keyed.df
    (prior.keeps_routine expand loadedAt (fun i hi => (c.text i hi).2.2)) c.text readOffset
  have through := prior.append setup
  have src : args.regs.get .rsi = b.info.base + BitVec.ofNat 64 info.offset := by
    simp (config := {decide := true}) only [args, infoCopyState, Regs.get_set_same, Regs.get_set_ne,
      keyed.infoPtr, byteView_read64, serialization.offset, BitVec.add_comm]
  have dst : args.regs.get .rdi = dest.base := by
    simp (config := {decide := true}) only [args, infoCopyState, Regs.get_set_same, Regs.get_set_ne, keyed.scratch]
    rfl
  have count : args.regs.get .rcx = BitVec.ofNat 64 info.bytes.size := by
    simp (config := {decide := true}) only [args, infoCopyState, Regs.get_set_same, keyed.infoCount]
  have atCopy : args.rip = routineAddress base expand + 0x80#64 := by
    change ready.rip + 18#64 = _
    rw [keyed.pc, BitVec.add_assoc]
    rfl
  have argsLive : args.ms = none := keyed.live
  have argsDF : args.flags.df = false := keyed.df
  have destValid : dest.Valid := regionSlice_valid _ _ _ c.valid.scratch (by first | decide | omega)
  have destInside (p : Val) : dest.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by first | decide | omega) p
  have srcIn (i : Nat) (hi : i < info.bytes.size) : b.info.Contains (args.regs.get .rsi + BitVec.ofNat 64 i) := by
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.valid.info _ (by have := msgIndex (i + 1) (by first | decide | omega); omega)
  have separate (i : Nat) (hi : i < info.bytes.size) :
      info.bytes.size ≤ (args.regs.get .rsi + BitVec.ofNat 64 i - args.regs.get .rdi).toNat := by
    rw [dst]
    exact caller_outside_delta dest destValid _ (fun h => c.valid.scratchInput.2.1 _ ⟨destInside _ h, srcIn i hi⟩)
  have outputIn (i : Nat) (hi : i < info.bytes.size) : b.scratch.Contains (args.regs.get .rdi + BitVec.ofNat 64 i) := by
    rw [dst]
    exact destInside _ (caller_region_contains_offset dest destValid i hi)
  have decoded : Crypto.HMACSHA256.X86_64.decodeAt expand 0x80 = some copyByte := by decide +kernel
  have execution := linked_copy_fetched_observes args (by simp [Crypto.HMACSHA256.X86_64.localBodies])
    decoded (by decide +kernel) atCopy (through.keeps_routine expand loadedAt (fun i hi => (c.text i hi).2.2))
    (fun i hi => (c.text i hi).2.2)
    (by rw [atCopy]; exact fetch_rights (fun i hi => ⟨(c.text i hi).1, (c.text i hi).2.1⟩) (by decide +kernel))
    argsLive argsDF count infoBound separate
    (fun i hi => ⟨c.canonicalBuffers _ (.inl (.inr (.inr (.inl (srcIn i hi))))), c.readableInfo _ (srcIn i hi)⟩)
    (fun i hi => ⟨c.canonicalBuffers _ (.inr (.inl (outputIn i hi))), c.writableScratch _ (outputIn i hi)⟩)
  have before := copySteps_prefix args info.bytes.size info.bytes.size argsLive argsDF count infoBound separate (Nat.le_refl _)
  have stopped : copied.regs.get .rcx = 0 := by
    simpa only [Nat.sub_self] using before.remaining
  have exit : out = {copied with rip := copied.rip + 2#64} := copyByte_empty copied before.live stopped
  have pc : out.rip = routineAddress base expand + 0x82#64 := by
    rw [exit]
    change copied.rip + 2#64 = _
    rw [before.rip, atCopy, BitVec.add_assoc]
    rfl
  have keep (r : GPR) (notSI : r ≠ .rsi) (notDI : r ≠ .rdi) (notCX : r ≠ .rcx) :
      out.regs.get r = ready.regs.get r := by
    rw [exit]
    change copied.regs.get r = _
    rw [before.otherRegs _ notSI notDI notCX]
    simp only [args, infoCopyState, Regs.get_set_ne _ _ _ _ notSI.symm,
      Regs.get_set_ne _ _ _ _ notDI.symm, Regs.get_set_ne _ _ _ _ notCX.symm]
  have unchanged (p : Val) (outside : ¬ dest.Contains p) : out.mem.read p = ready.mem.read p := by
    rw [exit]
    exact before.frame p (by rw [dst]; exact caller_outside_delta dest destValid p outside)
  refine ⟨out, _, setup.append execution, ?_,
    ⟨pc, (keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans keyed.sp, ?_, ?_,
      (keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans keyed.scratch,
      (keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans keyed.output,
      (keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans keyed.lengthValue,
      (keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)).trans keyed.infoCount, ?_, ?_, ?_, ?_⟩⟩
  · rw [atCopy, src, dst]
    rfl
  · rw [exit]
    exact before.live
  · rw [exit]
    exact (congrArg Flags.df before.flags).trans argsDF
  · intro i
    have region : regionSlice b.stack (extra + 8) 64 = ⟨localStack s, 64⟩ := (c.top_slice 8 64 (by decide))
    have stack : b.stack.Contains (localStack s + BitVec.ofNat 64 i.val) := by
      have on := caller_region_contains_offset _ (c.slice_valid (extra + 8) 64 (by first | decide | omega)) i.val i.isLt
      have addr : (regionSlice b.stack (extra + 8) 64).base = localStack s := congrArg Region.base region
      rw [← addr]
      exact c.stack_inside (extra + 8) 64 (by first | decide | omega) on
    rw [unchanged _ (fun h => c.valid.stackScratch _ ⟨stack, destInside _ h⟩)]
    exact keyed.bytes i
  · intro i
    rw [exit]
    have bytes := before.bytes i.val i.isLt
    rw [src, dst, BitVec.add_assoc, ← BitVec.ofNat_add] at bytes
    exact bytes.trans (serialization.bytes i)
  · intro p on
    exact (unchanged p (fun h => c.valid.stackScratch p ⟨c.saved_inside p on, destInside p h⟩)).trans (keyed.spills p on)
  · intro p offStack offDest
    exact (unchanged p offDest).trans (keyed.frame p offStack)

theorem ExpandCall.copy_info {base au s b prk info length ready events}
    (c : ExpandCall base au s b prk info length) (room : 129 + info.bytes.size ≤ b.scratch.bytes)
    (prior : LinkedExecution base au s events ready) (keyed : KeyResult base b s ready prk info length) :
    ∃ out obs, LinkedExecution base au ready obs out ∧
      obs = rangeEvents infoCode ready ++ copyEvents (routineAddress base expand + 0x80#64)
        (b.info.base + BitVec.ofNat 64 info.offset) (b.scratch.base + 128#64) info.bytes.size ∧
      InfoResult base b s out prk info length :=
  c.toExpandLocalCall.copy_info room c.loaded prior keyed

end Crypto.HKDFSHA256.X86_64
