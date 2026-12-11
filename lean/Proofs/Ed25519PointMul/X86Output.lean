import Proofs.Ed25519PointMul.X86WordCopy

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_byte writeWords_outside read64_byte)

private def pointCopyBytes (n : Nat) : Nat := if n = 0 then 0 else 9 * n - 2

private theorem pointCopy_instruction (i : Fin 16) :
    checkedFragment pointDecode pointMulImage (468 + pointCopyBytes i.val) (stackCopyWord 0 i.val) = true := by
  exact (show ∀ i : Fin 16, checkedFragment pointDecode pointMulImage
    (468 + pointCopyBytes i.val) (stackCopyWord 0 i.val) = true from by decide +kernel) i

private theorem pointCopyCursor (s : Cpu) (i : Fin 16) (live : s.ms = none) :
    (run (stackCopyWord 0 i.val) s).rip = s.rip + BitVec.ofNat 64 (pointCopyBytes (i.val + 1) - pointCopyBytes i.val) := by
  let a := step (stackCopyRead (0 + 8 * i.val)) s
  have read := stackCopyRead_effect s (0 + 8 * i.val) live
  have active : a.ms = none := (congrArg Cpu.ms read).trans live
  have store := stackCopyWrite_effect a (8 * i.val) active
  change (step (stackCopyWrite (8 * i.val)) a).rip = _
  rw [store, show a.rip = _ from congrArg Cpu.rip read, BitVec.add_assoc, ← BitVec.ofNat_add]
  have size := (show ∀ i : Fin 16, (stackCopyRead (0 + 8 * i.val)).len + (stackCopyWrite (8 * i.val)).len =
    pointCopyBytes (i.val + 1) - pointCopyBytes i.val by decide +kernel) i
  simp only [size]

theorem stackCopyWord_granted (s : Cpu) (auth : Authority) (start i total : Nat) (live : s.ms = none)
    (read : ReadBytes auth (s.regs.get .rsp + BitVec.ofNat 64 start) total)
    (write : WriteBytes auth (s.regs.get .rbx) total) (fit : 8 * i + 8 ≤ total) :
    observedDataGrants auth (stackCopyWord start i) s := by
  let a := step (stackCopyRead (start + 8 * i)) s
  have effect := stackCopyRead_effect s (start + 8 * i) live
  have rb : a.regs.get .rbx = s.regs.get .rbx := by
    rw [show a = _ from effect, Regs.get_set_ne _ _ _ _ (by decide)]
  have seenRead : Crypto.BlsFpNeg.X86_64.localAccesses s (stackCopyRead (start + 8 * i)) =
      some [⟨false, s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i), 8⟩] := by
    simp [stackCopyRead, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  have seenStore : Crypto.BlsFpNeg.X86_64.localAccesses a (stackCopyWrite (8 * i)) =
      some [⟨true, a.regs.get .rbx + BitVec.ofNat 64 (8 * i), 8⟩] := by
    simp [stackCopyWrite, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset]
  change observedDataGrants auth [stackCopyRead (start + 8 * i), stackCopyWrite (8 * i)] s
  refine ⟨⟨[⟨false, s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i), 8⟩], seenRead, ?_⟩,
    ⟨[⟨true, a.regs.get .rbx + BitVec.ofNat 64 (8 * i), 8⟩], seenStore, ?_⟩, trivial⟩
  · intro event member p contains
    rw [List.mem_singleton] at member
    subst event
    obtain ⟨j, bound, atByte⟩ := contains
    change j < 8 at bound
    subst p
    change canonical (s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i) + BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rsp + BitVec.ofNat 64 (start + 8 * i) + BitVec.ofNat 64 j)
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using read (8 * i + j) (by omega)
  · intro event member p contains
    rw [List.mem_singleton] at member
    subst event
    obtain ⟨j, bound, atByte⟩ := contains
    change j < 8 at bound
    subst p
    change canonical (a.regs.get .rbx + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) = true ∧
      auth.writable (a.regs.get .rbx + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [rb, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write (8 * i + j) (by omega)

private theorem pointCopy_granted (s : Cpu) (auth : Authority) (i : Fin 16) (live : s.ms = none)
    (read : ReadBytes auth (s.regs.get .rsp) 128) (write : WriteBytes auth (s.regs.get .rbx) 128) :
    observedDataGrants auth (stackCopyWord 0 i.val) s :=
  stackCopyWord_granted s auth 0 i.val 128 live (by simpa only [BitVec.add_zero] using read) write
    (by have := i.isLt; omega)

def copyWordEvents (pc sp out : Val) (i : Nat) : List Event :=
  [(pc, stackCopyRead (8 * i), [⟨false, sp + BitVec.ofNat 64 (8 * i), 8⟩]),
    (pc + BitVec.ofNat 64 (stackCopyRead (8 * i)).len,
      stackCopyWrite (8 * i), [⟨true, out + BitVec.ofNat 64 (8 * i), 8⟩])]

private theorem copyWordObserved (s : Cpu) (i : Nat) (live : s.ms = none) :
    blockObservation (stackCopyWord 0 i) s = copyWordEvents s.rip (s.regs.get .rsp) (s.regs.get .rbx) i := by
  have h := stackCopyRead_effect s (8 * i) live
  simp only [stackCopyWord, Nat.zero_add, blockObservation, h]
  simp [copyWordEvents, stackCopyRead, stackCopyWrite,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, Regs.get_set_ne]

def copyEvents (base sp out : Val) : Nat → List Event
  | 0 => []
  | n+1 => copyEvents base sp out n ++ copyWordEvents (base + BitVec.ofNat 64 (468 + pointCopyBytes n)) sp out n

theorem copyEvents_count (base sp out : Val) (n : Nat) :
    (copyEvents base sp out n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyEvents, List.length_append, ih]
    change 2 * n + 2 = 2 * (n+1)
    omega

private structure OutputLoop {base : Val} (c : Call base) (s : Cpu) (n : Nat) : Prop where
  path : NativePath base c.borrowed s (copyEvents base (s.regs.get .rsp) (s.regs.get .rbx) n) (stackCopyPrefix s 0 n)
  pc : (stackCopyPrefix s 0 n).rip = base + BitVec.ofNat 64 (468 + pointCopyBytes n)
  live : (stackCopyPrefix s 0 n).ms = none
  rsp : (stackCopyPrefix s 0 n).regs.get .rsp = s.regs.get .rsp
  output : (stackCopyPrefix s 0 n).regs.get .rbx = s.regs.get .rbx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem outputLoop {base : Val} (c : Call base) {s : Cpu} (text : loaded pointMulImage base s)
    (pc : s.rip = base + 468#64) (live : s.ms = none)
    (read : ReadBytes c.borrowed (s.regs.get .rsp) 128) (write : WriteBytes c.borrowed (s.regs.get .rbx) 128)
    (n : Nat) (bound : n ≤ 16) : OutputLoop c s n := by
  induction n with
  | zero => exact ⟨.nil _, pc, live, rfl, rfl⟩
  | succ n ih =>
    let i : Fin 16 := ⟨n, by omega⟩
    let mid := stackCopyPrefix s 0 n
    have old := ih (by omega)
    have control := stackCopyWord_effect mid 0 n old.live
    have grant := pointCopy_granted mid c.borrowed i old.live (old.rsp.symm ▸ read) (old.output.symm ▸ write)
    have place := fragmentPlacement_fromText (pointCopy_instruction i) old.pc
      (old.path.keepsLoaded c.wrapperCode text) c.wrapperCode grant control.live
    obtain ⟨events, step, count, trace⟩ := NativePath.ofSeedAccess place
    rw [trace, copyWordObserved mid n old.live, show mid.rip = _ from old.pc, old.rsp, old.output] at step
    refine ⟨old.path.append step, ?_, control.live, control.stack.trans old.rsp, control.output.trans old.output⟩
    change (run (stackCopyWord 0 n) mid).rip = _
    rw [pointCopyCursor mid i old.live, show mid.rip = _ from old.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have ordered : pointCopyBytes n ≤ pointCopyBytes (n+1) := by unfold pointCopyBytes; split <;> split <;> omega
    have simplify : 468 + pointCopyBytes n + (pointCopyBytes (n+1) - pointCopyBytes n) =
        468 + pointCopyBytes (n+1) := by omega
    rw [show i.val = n from rfl, simplify]

private theorem accumulatorAddress {base : Val} (c : Call base) {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64) :
    (accumulatorRegion c.cpu).base = s.regs.get .rsp := by
  rw [sp]
  unfold accumulatorRegion Child.output Child.outputStart slice stackRegion
  bv_omega

def successInstr : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def outputEvents (base sp out : Val) : List Event :=
  copyEvents base sp out 16 ++ [(base + 610#64, successInstr, [])]

structure OutputResult {base : Val} (c : Call base) (s t : Cpu) : Prop where
  path : NativePath base c.borrowed s (outputEvents base (s.regs.get .rsp) (s.regs.get .rbx)) t
  pc : t.rip = base + 612#64
  live : t.ms = none
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  status : t.regs.get .rax = 0#64
  bytes : pointAt t (outputRegion c.cpu).base = pointAt s (accumulatorRegion c.cpu).base
  frame : ∀ p, ¬(outputRegion c.cpu).Contains p → t.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem outputReplay {base : Val} (c : Call base) {s : Cpu} {events : List Event}
    (prefixRun : NativePath base c.borrowed c.cpu events s) (finish : LoopBoundary c s 0) :
    ∃ t, OutputResult c s t := by
  have sp := finish.sp
  have dst := finish.dest
  have acc := accumulatorAddress c sp
  have src : ReadBytes c.borrowed (s.regs.get .rsp) 128 := by
    intro j bound
    rw [← acc]
    have valid : (accumulatorRegion c.cpu).Valid :=
      Crypto.Ed25519.PointEncode.ARM64.slice_valid c.stackValid (by change 848 ≤ 1160; decide) (by decide)
    have p := caller_region_contains_offset _ valid j bound
    exact ⟨c.slotCanonical (by decide) (by decide) _ p, c.slotRead (by decide) (by decide) _ p⟩
  have dstGrant : WriteBytes c.borrowed (s.regs.get .rbx) 128 := by
    intro j bound
    rw [dst]
    have p := caller_region_contains_offset _ c.outputFits j bound
    exact ⟨c.addresses _ (.inr (.inr p)), c.outputWrite _ p, .inr p⟩
  have text := (c.keepsText prefixRun c.text).wrapper
  have copy := outputLoop c text finish.pc finish.live src dstGrant 16 (by decide)
  let t := stackCopyPrefix s 0 16
  have apart : ∀ i : Fin 16, ∀ j : Fin 8,
      8 * i.val ≤ (stackCopySource s 0 + BitVec.ofNat 64 (8 * i.val) +
        BitVec.ofNat 64 j.val - stackCopyTarget s).toNat := by
    intro i j
    unfold stackCopySource stackCopyTarget
    rw [BitVec.add_zero, ← acc, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    have valid : (accumulatorRegion c.cpu).Valid :=
      Crypto.Ed25519.PointEncode.ARM64.slice_valid c.stackValid (by change 848 ≤ 1160; decide) (by decide)
    let p := (accumulatorRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val)
    have hp : (accumulatorRegion c.cpu).Contains p := caller_region_contains_offset _ valid _ (by
      have := i.isLt; have := j.isLt; change _ < 128; omega)
    have no : ¬(outputRegion c.cpu).Contains p := fun hit =>
      c.stackOutput _ ⟨slice_inside c.stackValid (by change 848 ≤ 1160; decide) (by decide) p hp, hit⟩
    exact Nat.le_trans (by have := i.isLt; change 8 * i.val ≤ 128; omega)
      (caller_outside_delta _ c.outputFits p no)
  have memory := (stackCopyPrefix_effect s 0 16 finish.live apart 16 (by decide)).mem
  let out := step successInstr t
  have success : out = {t with
      regs := t.regs.set .rax 0#64
      rip := t.rip + 2#64
      flags := Flags.logic .d 0 (t.oracle.bits t.oracle.cursor) t.flags
      oracle := {t.oracle with cursor := t.oracle.cursor + 1}} := by
    change step successInstr t = _
    unfold successInstr
    rw [step_xor_reg_reg _ _ _ (show Live t from copy.live)]
    simp [Cpu.getReg, Value.writeView, Value.trunc]
  have awake : out.ms = none := (congrArg Cpu.ms success).trans copy.live
  have cursor : t.rip = base + 610#64 := copy.pc
  have place := fragmentPlacement_fromText (decoder := pointDecode) (off := 610) (code := [successInstr])
    (by decide +kernel) cursor (copy.path.keepsLoaded c.wrapperCode text) c.wrapperCode
    ⟨⟨[], rfl, by simp⟩, trivial⟩ awake
  obtain ⟨lastEvents, tail, _, trace⟩ := NativePath.ofSeedAccess place
  have seen : blockObservation [successInstr] t = [(t.rip, successInstr, [])] := rfl
  rw [trace, seen, cursor] at tail
  refine ⟨out, ⟨copy.path.append tail, ?_, awake, (congrArg (fun x : Cpu => x.regs.get .rsp) success).trans ?_,
    ?_, ?_, ?_⟩⟩
  · rw [show out.rip = _ from congrArg Cpu.rip success, cursor, BitVec.add_assoc]
    rfl
  · exact (Regs.get_set_ne _ _ _ _ (by decide)).trans (copy.rsp.trans sp)
  · rw [success, Regs.get_set_same]
  · apply Vector.ext
    intro j hj
    let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
    have addr (q : Val) : q + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 k.val =
        q + BitVec.ofNat 64 j := by rw [BitVec.add_assoc, ← BitVec.ofNat_add, show k.val = j % 8 from rfl, Nat.div_add_mod]
    have h := writeWords_byte (byteView s.mem) (s.regs.get .rbx) (stackCopyValue s 0) 16 (j / 8) k (by omega) (by decide)
    rw [addr, stackCopyValue, stackCopySource, BitVec.add_zero, byteView_read64, read64_byte, addr, dst, ← acc] at h
    simp only [pointAt, Vector.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    change (byteView out.mem).read8 _ = (byteView s.mem).read8 _
    rw [(congrArg Cpu.mem success), show byteView t.mem = _ from memory]
    rw [stackCopyTarget, dst]
    exact h
  · intro p outside
    have delta := caller_outside_delta _ c.outputFits p outside
    change (byteView out.mem).read8 p = (byteView s.mem).read8 p
    rw [(congrArg Cpu.mem success), show byteView t.mem = _ from memory]
    unfold stackCopyTarget
    rw [dst]
    simp only [Arm64.Memory.read8, writeWords_outside _ _ _ 16 p delta]

end Crypto.Ed25519.PointMul.X86_64
