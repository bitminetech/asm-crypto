import Proofs.HKDFSHA256.RISCV64ExpandKey
import Proofs.HMACSHA256.RISCV64CopyExecution

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open scoped Crypto.HMACSHA256.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (routineAddress runOps runOpsEvents RangeReady decodeRange ProgramExecution
  RoutineGrant routine_readonly_of_exec linked_ready_range_executes localBodies read_of_grant
  complete_copy copy_payload_fetched copyWidth copyPayloadEvents enteredFrame)

set_option maxRecDepth 8192
set_option maxHeartbeats 4900000

private abbrev Op := Crypto.HMACSHA256.RISCV64.Op

def infoCode : List Op := [
  .scalar ⟨.load .double 30 18 8, 4⟩,
  .scalar ⟨.add 30 30 18, 2⟩,
  .scalar ⟨.addi 29 19 128, 4⟩,
  .scalar ⟨.add 6 0 23, 2⟩]

def infoCopyState (s : CPU) : CPU :=
  let src := s.reg 18#5 + s.mem.read64 (s.reg 18#5 + 8#64)
  let args := ((s.put 30 src).put 29 (s.reg 19#5 + 128#64)).put 6 (s.reg 23#5)
  args.advance 12

private theorem info_model (s : CPU) : runOps infoCode s = infoCopyState s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) only [infoCode, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, infoCopyState,
    reg_put, reg_advance, pc_put, pc_advance, memory_advance, memory_put, if_true, if_false, zero, BitVec.zero_add]
  simp [CPU.put, CPU.advance, Vector.set_set, BitVec.add_comm (s.reg 18#5), BitVec.add_assoc, zero]

theorem expand_info_fetched (base : Addr) (s : CPU) (pc : s.pc = routineAddress base expand + 0x66#64)
    (code : RoutineGrant base expand s.mem)
    (read : (Access.read (s.reg 18#5 + 8#64) .double).permitted s.mem = true) :
    ProgramExecution base s (runOpsEvents infoCode s) (infoCopyState s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x66 s infoCode := by
    unfold infoCode
    hmac_range_permissions pc aligned exec read read read read
  rw [← info_model]
  exact linked_ready_range_executes expand base 0x66 s infoCode (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

open Crypto.HMACSHA256.RISCV64 (PreservesPointers)

structure InfoResult (base : Addr) (b : ExpandBuffers) (s out : CPU) (prk info : ByteList) (length : Nat) : Prop where
  pc : out.pc = routineAddress base expand + 0x9c#64
  sp : out.reg 2#5 = localStack s
  scratch : out.reg 19#5 = b.scratch.base
  output : out.reg 20#5 = b.output.base
  lengthValue : out.reg 21#5 = BitVec.ofNat 64 length
  count : out.reg 23#5 = BitVec.ofNat 64 info.bytes.size
  keyAt : ∀ i : Fin 64, out.mem.read8 (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  infoAt : ∀ i : Fin info.bytes.size, out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  spills : ∀ p, (savedFrame s).Contains p → out.mem.cells p = (enteredFrame .hkdfExpand s).mem.cells p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (regionSlice b.scratch 128 info.bytes.size).Contains p →
    out.mem.cells p = s.mem.cells p
  platform : PreservesPointers s out

theorem ExpandCall.copy_info {base s b prk info length ready events} (c : ExpandCall base s b prk info length)
    (space : 129 + info.bytes.size ≤ b.scratch.bytes)
    (prior : ProgramExecution base s events ready) (keyed : KeyResult base b s ready prk info length) :
    ∃ out obs, ProgramExecution base ready obs out ∧
      obs = runOpsEvents infoCode ready ++ copyPayloadEvents (routineAddress base expand + 0x72#64)
        (b.info.base + BitVec.ofNat 64 info.offset) (b.scratch.base + 128#64) info.bytes.size ∧
      obs.length = 7 + 8 * (info.bytes.size / 8) + 7 * (info.bytes.size % 8) ∧
      InfoResult base b s out prk info length := by
  let dest := regionSlice b.scratch 128 info.bytes.size
  let args := infoCopyState ready
  have infoBound : info.bytes.size < 2 ^ 64 := by have := c.data.infoLength; omega
  have serialization : EncodedByteList ready.mem b.info.base info := by
    apply c.data.infoBytes.preserved c.data.infoLayout c.data.infoFits c.valid.info
    intro p on
    exact keyed.frame p (fun h => c.valid.stackInput.2.1 p ⟨h, on⟩)
  have extent : 8 + 8 ≤ b.info.bytes := by
    have h := c.data.infoLayout.1
    have o := c.data.infoLayout.2.2.1
    have fits := c.data.infoFits
    omega
  have readOffset : (Access.read (ready.reg 18#5 + 8#64) .double).permitted ready.mem = true := by
    rw [keyed.infoPtr]
    exact read_of_grant c.infoAligned extent (by decide) ((prior.permissions _ _).2 c.infoRead)
  have setup := expand_info_fetched base ready keyed.pc (c.code.preserved prior) readOffset
  have through := prior.append setup
  have code := c.code.preserved through
  have src : args.reg 30#5 = b.info.base + BitVec.ofNat 64 info.offset := by
    simp (config := {decide := true}) only [args, infoCopyState, reg_advance, reg_put, if_false, if_true, keyed.infoPtr,
      serialization.offset]
  have dst : args.reg 29#5 = dest.base := by
    simp (config := {decide := true}) only [args, infoCopyState, reg_advance, reg_put, if_false, if_true, keyed.scratch]
    rfl
  have count : args.reg 6#5 = BitVec.ofNat 64 info.bytes.size := by
    simpa (config := {decide := true}) only [args, infoCopyState, reg_advance, reg_put, if_false, if_true] using keyed.count
  have atCopy : args.pc = routineAddress base expand + 0x72#64 := by
    change ready.pc + 12#64 = _
    rw [keyed.pc, BitVec.add_assoc]
    rfl
  have destValid : dest.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have destInside (p : Addr) : dest.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p
  have msgIndex (i : Nat) (near : i ≤ info.bytes.size) : info.offset + i ≤ b.info.bytes := by
    have h := c.data.infoLayout.2.2.2
    have off := c.data.infoLayout.2.2.1
    have fits := c.data.infoFits
    omega
  have separation (i : Nat) (hi : i < info.bytes.size) :
      info.bytes.size ≤ (args.reg 30#5 + BitVec.ofNat 64 i - args.reg 29#5).toNat := by
    rw [src, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_outside_delta dest destValid
    intro on
    exact c.valid.scratchInput.2.1 _ ⟨destInside _ on,
      caller_region_contains_offset _ c.valid.info _ (by have := msgIndex (i+1) (by omega); omega)⟩
  obtain ⟨tail, out, words, bytes, endPC, _, copied, written, registers⟩ :=
    complete_copy .hkdfInfo args info.bytes.size count infoBound separation
  have data (w : Bool) (off : Nat) (fit : off + (copyWidth w).bytes ≤ info.bytes.size)
      (aligned : off % (copyWidth w).bytes = 0) :
      (Access.read (args.reg 30#5 + BitVec.ofNat 64 off) (copyWidth w)).permitted args.mem = true ∧
      (Access.write (args.reg 29#5 + BitVec.ofNat 64 off) (copyWidth w)).permitted args.mem = true := by
    rw [src, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    change (Access.read (b.info.base + BitVec.ofNat 64 (info.offset + off)) _).permitted args.mem = true ∧
      (Access.write (b.scratch.base + 128#64 + BitVec.ofNat 64 off) _).permitted args.mem = true
    rw [BitVec.add_assoc (b.scratch.base), ← BitVec.ofNat_add]
    have read : args.mem.canRead b.info.base b.info.bytes = true := (through.permissions _ _).2 c.infoRead
    have write : args.mem.canWrite b.scratch.base b.scratch.bytes = true :=
      ((through.permissions _ _).1).trans c.scratchWrite
    have srcBounds := msgIndex (off + (copyWidth w).bytes) fit
    have offAligned : info.offset % 8 = 0 := c.data.infoLayout.2.1
    cases w
    · have srcFit : info.offset + off + 1 ≤ b.info.bytes := by
        change _ + _ + 1 ≤ b.info.bytes at srcBounds
        omega
      have dstFit : 128 + off + 1 ≤ b.scratch.bytes := by
        change _ + 1 ≤ info.bytes.size at fit
        omega
      exact ⟨InRegion.permitted_read ⟨info.offset + off, srcFit, Nat.mod_one _, rfl⟩ (Nat.mod_one _) read,
        InRegion.permitted_write ⟨128 + off, dstFit, Nat.mod_one _, rfl⟩ (Nat.mod_one _) write⟩
    · have srcFit : info.offset + off + 8 ≤ b.info.bytes := by
        change _ + _ + 8 ≤ b.info.bytes at srcBounds
        omega
      have dstFit : 128 + off + 8 ≤ b.scratch.bytes := by
        change _ + 8 ≤ info.bytes.size at fit
        omega
      have byteAlign : off % 8 = 0 := aligned
      exact ⟨InRegion.permitted_read ⟨info.offset + off, srcFit, by change (info.offset + off) % 8 = 0; omega, rfl⟩ c.infoAligned read,
        InRegion.permitted_write ⟨128 + off, dstFit, by change (128 + off) % 8 = 0; omega, rfl⟩ c.scratchAligned write⟩
  obtain ⟨trace, copy, steps, observations⟩ :=
    copy_payload_fetched .hkdfInfo base args tail out info.bytes.size atCopy code.loaded
      (routine_readonly_of_exec code.executable) code.aligned code.executable count infoBound separation data words bytes
  have unchanged (p : Addr) (off : ¬ dest.Contains p) : out.mem.cells p = ready.mem.cells p :=
    written p (by rw [dst]; exact caller_outside_delta dest destValid p off)
  have keep (r : Reg) (nz : r ≠ 0) (no6 : r ≠ 6) (no29 : r ≠ 29) (no30 : r ≠ 30) (no31 : r ≠ 31) :
      out.reg r = ready.reg r := by
    rw [registers r no6 no29 no30 no31]
    simp only [args, infoCopyState, reg_advance, reg_put, if_neg nz, if_neg no6, if_neg no29, if_neg no30]
  have sp : out.reg 2#5 = localStack s := (keep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans keyed.sp
  have outPC : out.pc = routineAddress base expand + 0x9c#64 := by
    rw [endPC, atCopy, BitVec.add_assoc]
    rfl
  have countSetup : (runOpsEvents infoCode ready).length = 4 := rfl
  refine ⟨out, _, setup.append copy, ?_, ?_, ⟨outPC, sp,
    (keep 19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans keyed.scratch,
    (keep 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans keyed.output,
    (keep 21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans keyed.length,
    (keep 23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans keyed.count,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [observations, atCopy, src, dst]
    rfl
  · rw [List.length_append, countSetup, steps]
    omega
  · intro i
    have stack : b.stack.Contains (localStack s + BitVec.ofNat 64 i.val) := by
      have eq : regionSlice b.stack 720 64 = ⟨localStack s, 64⟩ := by
        simpa only [BitVec.add_zero] using c.local_region 0 64
      have valid : (regionSlice b.stack 720 64).Valid :=
        regionSlice_valid _ _ _ c.valid.stack ((congrArg Region.bytes c.stack_eq).symm ▸ (by decide : 720 + 64 ≤ 928))
      have inside := caller_region_contains_offset _ valid _ i.isLt
      have addr : (regionSlice b.stack 720 64).base = localStack s := congrArg Region.base eq
      rw [← addr]
      exact c.stack_slice_inside 720 64 (by decide) _ inside
    exact ((show MemoryFrame dest.Contains ready.mem out.mem from unchanged).read8
      (fun h => c.valid.stackScratch _ ⟨stack, destInside _ h⟩)).trans (keyed.bytes i)
  · intro i
    have atByte := copied i.val i.isLt
    rw [src, dst, BitVec.add_assoc, ← BitVec.ofNat_add] at atByte
    exact atByte.trans (serialization.bytes i)
  · intro p on
    exact (unchanged p (fun h => c.valid.stackScratch p ⟨c.saved_inside _ on, destInside _ h⟩)).trans (keyed.spills p on)
  · intro p stack off
    exact (unchanged p off).trans (keyed.frame p stack)

  · apply keyed.platform.trans
    intro r hr
    rcases hr with rfl | rfl <;>
      exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide)

end Crypto.HKDFSHA256.RISCV64
