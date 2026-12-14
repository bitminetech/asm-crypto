import Proofs.HKDFSHA256.RISCV64ExpandReturn
import Proofs.HKDFSHA256.ExpandLoop
import Proofs.ARM64.ImportedDisclosure

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open scoped Crypto.HMACSHA256.RISCV64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice stackRegion_aligned frame_base_end)
open Crypto.HMACSHA256.RISCV64 (routineAddress decodeRange runOps runOpsEvents RangeReady
  ProgramExecution linked_ready_range_executes localBodies routine_readonly_of_exec RoutineGrant
  enteredFrame KeyResources keyInputRegion keyBlockRegion keyWorkspace key key_execution_from_caller_at
  keyStepBound KeyTrace frameSlot ShaCode shaAddress setPC setPC_reg)

set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

private abbrev Op := Crypto.HMACSHA256.RISCV64.Op

def expandKeyCode : List Op :=
  [.scalar ⟨.add 10 0 9, 2⟩, .scalar ⟨.add 11 0 2, 2⟩, .jal 1 398#64]

def expandKeyState (base : Addr) (s : CPU) : CPU :=
  setPC (((s.put 10 (s.reg 9)).put 11 (s.reg 2)).put 1 (routineAddress base expand + 0x66#64))
    (routineAddress base key)

private theorem expand_key_model (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x5e#64) :
    runOps expandKeyCode s = expandKeyState base s := by
  have target : routineAddress base expand + 0x62#64 + 398#64 = routineAddress base key := by
    have offset : BitVec.ofInt 64 expand.offset + (0x62#64 + 398#64) = BitVec.ofInt 64 key.offset := by decide +kernel
    simp only [routineAddress, BitVec.add_assoc, offset]
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  have atTarget : routineAddress base expand + 496#64 = routineAddress base key := by
    rw [BitVec.add_assoc] at target
    exact target
  simp (config := {decide := true}) only [expandKeyCode, expandKeyState, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, reg_put, reg_advance, pc_put, pc_advance, zero,
    BitVec.zero_add, if_true, if_false]
  simp [setPC, CPU.advance, CPU.put, BitVec.add_assoc, pc, atTarget, zero]

theorem expand_key_fetched (base : Addr) (s : CPU)
    (pc : s.pc = routineAddress base expand + 0x5e#64) (code : RoutineGrant base expand s.mem) :
    ProgramExecution base s (runOpsEvents expandKeyCode s) (expandKeyState base s) := by
  have aligned := code.aligned
  have exec := code.executable
  have ready : RangeReady expand base s.mem 0x5e s expandKeyCode := by
    unfold expandKeyCode
    hmac_range_permissions pc aligned exec pc pc pc pc
  rw [← expand_key_model base s pc]
  exact linked_ready_range_executes expand base 0x5e s expandKeyCode (by simp [localBodies]) code.loaded
    (routine_readonly_of_exec exec) ready

theorem ExpandCall.stack_slice_inside {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off size : Nat) (fits : off + size ≤ 928) (p : Addr) (inSlice : (regionSlice b.stack off size).Contains p) :
    b.stack.Contains p :=
  regionSlice_inside _ _ _ c.valid.stack ((congrArg Region.bytes c.stack_eq).symm ▸ fits) p inSlice

theorem ExpandCall.local_below {base s b prk info length} (c : ExpandCall base s b prk info length) :
    720 ≤ (localStack s).toNat := by
  have total := c.stackAvailable
  have endFrame := frame_base_end (s.reg 2) 208 (by omega)
  change (localStack s).toNat + 208 = (s.reg 2).toNat at endFrame
  omega

theorem ExpandCall.stack_sha_away {base s b prk info length} (c : ExpandCall base s b prk info length) :
    b.stack.Disjoint (callerImage (shaAddress base)) := by
  intro p pair
  exact c.valid.codeReadOnly p (.inr (.inr (.inr pair.2))) (.inr (.inr pair.1))

private theorem region_read_byte {m : Arm64.Memory} {r : Region} (whole : m.canRead r.base r.bytes = true)
    (p : Addr) (inRegion : r.Contains p) : m.canRead p 1 = true := by
  obtain ⟨i, addr⟩ := Crypto.ARM64.Imported.disclosure_region_offset r p inRegion
  have bound := i.isLt
  have within : InRegion r.base r.bytes p .byte :=
    ⟨i.val, by change i.val + 1 ≤ r.bytes; omega, by exact Nat.mod_one _, addr⟩
  exact within.readable whole

theorem ExpandCall.key_grants {base s b prk info length} (c : ExpandCall base s b prk info length)
    {t : CPU} {events} (through : ProgramExecution base s events t)
    (sp : t.reg 2#5 = localStack s) (src : t.reg 10#5 = b.prk.base) (out : t.reg 11#5 = localStack s) :
    KeyResources base t b.prk.bytes := by
  let keyBlock := regionSlice b.stack 720 64
  let nested := regionSlice b.stack 128 592
  have size : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  have source : keyInputRegion t b.prk.bytes = b.prk := by
    unfold keyInputRegion
    rw [src]
  have dest : keyBlockRegion t = keyBlock := by
    unfold keyBlockRegion
    rw [out]
    simpa only [keyBlock, BitVec.add_zero] using (c.local_region 0 64).symm
  have work : keyWorkspace t = nested := by
    unfold keyWorkspace nested
    rw [sp, c.stack_eq, stackRegion_slice _ 928 128 592 (by decide)]
    unfold localStack stackRegion
    rw [BitVec.sub_sub]
    rfl
  have blockInside (p : Addr) : keyBlock.Contains p → b.stack.Contains p :=
    c.stack_slice_inside 720 64 (by decide) p
  have workInside (p : Addr) : nested.Contains p → b.stack.Contains p :=
    c.stack_slice_inside 128 592 (by decide) p
  have aligned : (localStack s).toNat % 16 = 0 :=
    stackRegion_aligned _ 208 c.stackAligned (by decide) (by have := c.stackAvailable; omega)
  refine {
    available := by rw [sp]; exact (by have h := c.local_below; omega)
    aligned := by rw [sp]; exact aligned
    inputAligned := by rw [src]; exact c.prkAligned
    blockAligned := by rw [out]; exact c.local_alignment
    inputValid := by rw [source]; exact c.valid.prk
    blockValid := by rw [dest]; exact regionSlice_valid _ _ _ c.valid.stack (by omega)
    blockInput := by rw [dest, source]; exact fun p h => c.valid.stackInput.1 p ⟨blockInside p h.1, h.2⟩
    stackInput := by rw [work, source]; exact fun p h => c.valid.stackInput.1 p ⟨workInside p h.1, h.2⟩
    stackBlock := by
      rw [work, dest]
      exact regionSlices_disjoint _ 128 592 720 64 c.valid.stack (by decide) (by omega)
    stackImage := by rw [work]; exact fun p h => c.stack_sha_away p ⟨workInside p h.1, h.2⟩
    blockImage := by rw [dest]; exact fun p h => c.stack_sha_away p ⟨blockInside p h.1, h.2⟩
    inputRead := by
      intro p hp
      rw [source] at hp
      exact (through.permissions _ _).2 (region_read_byte c.prkRead p hp)
    blockWrite := by
      intro p hp
      rw [dest] at hp
      exact ((through.permissions _ _).1).trans (c.stackWrite p (blockInside p hp))
    stackRead := by
      intro p hp
      rw [work] at hp
      exact (through.permissions _ _).2 (c.stackRead p (workInside p hp))
    stackWrite := by
      intro p hp
      rw [work] at hp
      exact ((through.permissions _ _).1).trans (c.stackWrite p (workInside p hp)) }

open Crypto.HMACSHA256.RISCV64 (PreservesPointers)

structure KeyResult (base : Addr) (b : ExpandBuffers) (s out : CPU) (prk info : ByteList) (length : Nat) : Prop where
  pc : out.pc = routineAddress base expand + 0x66#64
  sp : out.reg 2#5 = localStack s
  infoPtr : out.reg 18#5 = b.info.base
  scratch : out.reg 19#5 = b.scratch.base
  output : out.reg 20#5 = b.output.base
  length : out.reg 21#5 = BitVec.ofNat 64 length
  count : out.reg 23#5 = BitVec.ofNat 64 info.bytes.size
  bytes : ∀ i : Fin 64, out.mem.read8 (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  spills : ∀ p, (savedFrame s).Contains p → out.mem.cells p = (enteredFrame .hkdfExpand s).mem.cells p
  frame : ∀ p, ¬ b.stack.Contains p → out.mem.cells p = s.mem.cells p
  platform : PreservesPointers s out

theorem ExpandCall.normalize_key {base s b prk info length ready events} (c : ExpandCall base s b prk info length)
    (prior : ProgramExecution base s events ready) (preflight : Preflight base b s ready prk info length)
    (ok : expandStatus b prk info length = 0) :
    ∃ out trace sub, ProgramExecution base ready trace out ∧ trace.length ≤ 3 + keyStepBound prk.bytes.size ∧
      trace = runOpsEvents expandKeyCode ready ++ sub ∧ KeyTrace base (expandKeyState base ready) prk sub ∧
      KeyResult base b s out prk info length := by
  let called := expandKeyState base ready
  have atCall := preflight.next
  rw [ok] at atCall
  obtain ⟨pc, params, count⟩ := atCall
  have run := expand_key_fetched base ready pc (c.code.preserved prior)
  have through := prior.append run
  have stack : called.reg 2#5 = localStack s := by
    simpa (config := {decide := true}) only [called, expandKeyState, setPC_reg, reg_put, if_false] using preflight.sp
  have src : called.reg 10#5 = b.prk.base := by
    simpa (config := {decide := true}) only [called, expandKeyState, setPC_reg, reg_put, if_false, if_true] using params.prk
  have dst : called.reg 11#5 = localStack s := by
    simpa (config := {decide := true}) only [called, expandKeyState, setPC_reg, reg_put, if_false, if_true] using preflight.sp
  have typed : EncodedByteList called.mem (called.reg 10#5) prk := by
    rw [src, show called.mem = ready.mem from rfl, preflight.memory]
    apply c.data.prkBytes.preserved c.data.prkLayout c.data.prkFits c.valid.prk
    intro p on
    exact c.spill_frame p (fun h => c.valid.stackInput.1 p ⟨c.saved_inside p h, on⟩)
  have link : called.reg 1#5 = routineAddress base expand + 0x66#64 := by
    simp (config := {decide := true}) only [called, expandKeyState, setPC_reg, reg_put, if_false, if_true]
  have aligned : (called.reg 1#5).toNat % 2 = 0 := by
    rw [link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod]
    rw [c.code.aligned]
    decide
  let grants := c.keyCode.preserved through
  obtain ⟨out, trace, inside, bound, returnPC, backSP, _, regs, block, frame, traceProof, pointers⟩ :=
    key_execution_from_caller_at base called prk b.prk.bytes rfl c.data.prkLayout c.data.prkFits c.data.prkSize
      c.data.prkLength typed (c.key_grants through stack src dst) (c.shaCode.preserved_by_execution through)
      grants.loaded grants.aligned grants.executable aligned
  have footprint : keyWorkspace called = regionSlice b.stack 128 592 := by
    unfold keyWorkspace
    rw [stack, c.stack_eq, stackRegion_slice _ 928 128 592 (by decide)]
    unfold localStack stackRegion
    rw [BitVec.sub_sub]
    rfl
  have keyBlock : keyBlockRegion called = regionSlice b.stack 720 64 := by
    unfold keyBlockRegion
    rw [dst]
    simpa only [BitVec.add_zero] using (c.local_region 0 64).symm
  have keep (i : Fin 13) (nonzero : (frameSlot i.val).register ≠ 0)
      (no1 : (frameSlot i.val).register ≠ 1) (no10 : (frameSlot i.val).register ≠ 10)
      (no11 : (frameSlot i.val).register ≠ 11) :
      out.reg (frameSlot i.val).register = ready.reg (frameSlot i.val).register :=
    (regs i).trans (by simp only [called, expandKeyState, setPC_reg, reg_put, if_neg nonzero, if_neg no1, if_neg no10, if_neg no11])
  refine ⟨out, _, trace, run.append inside, ?_, rfl, ⟨b.prk.bytes, traceProof⟩,
    ⟨returnPC.trans link, backSP.trans stack,
      (keep ⟨3, by decide⟩ (by decide) (by decide) (by decide) (by decide)).trans params.info,
      (keep ⟨4, by decide⟩ (by decide) (by decide) (by decide) (by decide)).trans params.scratch,
      (keep ⟨5, by decide⟩ (by decide) (by decide) (by decide) (by decide)).trans params.output,
      (keep ⟨6, by decide⟩ (by decide) (by decide) (by decide) (by decide)).trans params.length,
      (keep ⟨8, by decide⟩ (by decide) (by decide) (by decide) (by decide)).trans count, ?_, ?_, ?_, ?_⟩⟩
  · have len : (runOpsEvents expandKeyCode ready).length = 3 := rfl
    rw [List.length_append, len]
    omega
  · simpa only [dst] using block
  · intro p on
    have saved : savedFrame s = regionSlice b.stack 816 104 := (c.local_region 96 104).symm
    have size : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
    refine (frame p ?_ ?_).trans (congrArg (·.cells p) preflight.memory)
    · rw [footprint]
      exact fun h => regionSlices_disjoint _ 128 592 816 104 c.valid.stack (by decide) (by omega) p ⟨h, saved ▸ on⟩
    · rw [keyBlock]
      exact fun h => regionSlices_disjoint _ 720 64 816 104 c.valid.stack (by decide) (by omega) p ⟨h, saved ▸ on⟩
  · intro p off
    have changed := frame p (fun h => off (c.stack_slice_inside 128 592 (by decide) p (footprint ▸ h)))
      (fun h => off (c.stack_slice_inside 720 64 (by decide) p (keyBlock ▸ h)))
    change out.mem.cells p = ready.mem.cells p at changed
    rw [changed, preflight.memory]
    exact c.spill_frame p (fun h => off (c.saved_inside p h))

  · apply preflight.platform.trans
    refine (show PreservesPointers ready called from ?_).trans pointers
    intro r hr
    rcases hr with rfl | rfl <;>
      simp (config := {decide := true}) only [called, expandKeyState, setPC_reg, reg_put, if_false]

end Crypto.HKDFSHA256.RISCV64
