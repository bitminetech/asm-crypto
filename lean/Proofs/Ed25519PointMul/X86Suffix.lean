import Proofs.Ed25519PointMul.X86SelectReplay
import Proofs.Ed25519PointMul.X86ChildReplay

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_byte writeWords_outside read64_byte)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)

set_option maxRecDepth 8192

private theorem byteIndex (i : Fin 256) :
    ((BitVec.ofNat 64 i.val &&& 0xffffffff#64) >>> (3 : Nat)) = BitVec.ofNat 64 (i.val / 8) :=
  (show ∀ j : Fin 256, ((BitVec.ofNat 64 j.val &&& 0xffffffff#64) >>> (3 : Nat)) =
    BitVec.ofNat 64 (j.val / 8) by decide +kernel) i

private theorem bitIndex (i : Fin 256) :
    (BitVec.ofNat 64 i.val &&& 7#64).toNat = i.val % 8 :=
  (show ∀ j : Fin 256, (BitVec.ofNat 64 j.val &&& 7#64).toNat = j.val % 8 by decide +kernel) i

theorem scalarSelected_eq (s : Cpu) (i : Fin 256)
    (idx : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    scalarSelected s = ScalarBit (scalarAt s (s.regs.get .rbp)) i.val := by
  rw [scalarSelected, scalarAddress, idx, byteIndex, bitIndex, scalarBit_byte]
  simp only [scalarAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  simp only [Mem.readSize, Size.bytes, Mem.readN]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
  simp [BitVec.getLsbD_setWidth, Nat.mod_lt i.val (by decide : 0 < 8)]
  have small := Nat.mod_lt i.val (by decide : 0 < 8)
  omega

private theorem Call.workAddress {base : Val} (c : Call base) {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64) (j : Nat) :
    s.regs.get .rsp + BitVec.ofNat 64 j = (stackRegion c.cpu).base + BitVec.ofNat 64 (720 + j) := by
  rw [sp]
  unfold stackRegion
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
  bv_omega

private theorem Call.accumulator {base : Val} (c : Call base) {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64) :
    (Child.output .add c.cpu).base = s.regs.get .rsp := by
  have h := c.workAddress sp 0
  simpa [Child.output, Child.outputStart, slice] using h.symm

private theorem Call.doubled {base : Val} (c : Call base) {s : Cpu}
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64) :
    (Child.output .double c.cpu).base = s.regs.get .rsp + 128#64 := by
  have h := c.workAddress sp 128
  exact h.symm

private theorem latchKeeps {s : Cpu} (live : s.ms = none)
    (target : canonical (s.rip - 100#64) = true) (r : GPR) (hr : r ≠ .r12) :
    (run mulLatchCode s).regs.get r = s.regs.get r := by
  let a : Instr := ⟨.un .dec .d (.reg .r12), 3⟩
  let mid := step a s
  have effect := step_dec_reg .d .r12 (s := s) (len := 3) live
  have awake : mid.ms = none := (congrArg Cpu.ms effect).trans live
  have pc : mid.rip = s.rip + 3#64 := congrArg Cpu.rip effect
  have link : mid.rip + 2#64 + (-105#64) = s.rip - 100#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  change (step ⟨.jcc .ge (-105#64), 2⟩ mid).regs.get r = _
  rw [step_jcc _ _ awake (by intro _; rwa [link])]
  change mid.regs.get r = _
  rw [show mid = _ from effect, Regs.get_set_ne _ _ _ _ hr.symm]

private theorem selectionPoint (s : Cpu) (pick : Bool) (ready : SelectLoopPlacement s pick) :
    pointAt (selectPrefix s 16) (s.regs.get .rsp) =
      pointAt s (s.regs.get .rsp + if pick then 128#64 else 0#64) := by
  apply Vector.ext
  intro j hj
  let i := j / 8
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have idx : i < 16 := by dsimp [i]; omega
  let offset : Val := if pick then 128#64 else 0#64
  have address (p : Val) : p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k.val =
      p + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 1
    exact congrArg (BitVec.ofNat 64) (Nat.div_add_mod j 8)
  have h := writeWords_byte (byteView s.mem) (s.regs.get .rsp) (selectedFieldWord s pick) 16 i k idx (by decide)
  rw [address, selectedFieldWord, byteView_read64, read64_byte] at h
  have commute : s.regs.get .rsp + BitVec.ofNat 64 (8 * i) + offset =
      s.regs.get .rsp + offset + BitVec.ofNat 64 (8 * i) := by ac_rfl
  rw [wordOffset, show (if pick then 128#64 else 0#64) = offset from rfl, commute, address] at h
  simp only [pointAt, Vector.getElem_ofFn]
  apply congrArg UInt8.ofBitVec
  change (byteView (selectPrefix s 16).mem).read8 _ = (byteView s.mem).read8 _
  rw [(selectPrefix_effect s pick ready 16 (by decide)).memory]
  exact h

def suffixEvents (base scalar sp : Val) : List Event :=
  maskEvents (base + 403#64) scalar ++
    (selectorEvents (base + 430#64) sp 16 (by decide) ++ latchEvents (base + 463#64))

theorem suffixEvents_count (base scalar sp : Val) : (suffixEvents base scalar sp).length = 155 := by
  rw [suffixEvents, List.length_append, List.length_append, selectorEvents_count]
  rfl

structure SuffixResult {base : Val} (c : Call base) (i : Fin 256) (s t : Cpu) : Prop where
  pc : t.rip = if 0 < i.val then base + 363#64 else base + 468#64
  live : t.ms = none
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  counter : t.regs.get .r12 = (BitVec.ofNat 64 i.val - 1#64) &&& Size.d.mask
  scalar : t.regs.get .rbp = s.regs.get .rbp
  destination : t.regs.get .rbx = s.regs.get .rbx
  acc : pointAt t (Child.output .add c.cpu).base =
    if scalarSelected s then pointAt s (Child.output .add c.cpu).base
    else pointAt s (Child.output .double c.cpu).base
  frame : ∀ p, ¬(Child.output .add c.cpu).Contains p → t.mem.read p = s.mem.read p

set_option maxHeartbeats 3300000 in
theorem suffixReplay {base : Val} (c : Call base) (s : Cpu) (i : Fin 256)
    (text : TextLoaded base s) (pc : s.rip = base + 403#64) (live : s.ms = none)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64)
    (scalar : s.regs.get .rbp = (scalarRegion c.cpu).base)
    (idx : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    ∃ t, NativePath base c.borrowed s (suffixEvents base (scalarAddress s) (s.regs.get .rsp)) t ∧
      SuffixResult c i s t := by
  have scalarGrant : canonical (scalarAddress s) = true ∧ c.borrowed.readable (scalarAddress s) := by
    rw [scalarAddress, idx, byteIndex, scalar]
    have h := caller_region_contains_offset _ c.scalarFits (i.val / 8) (by have := i.isLt; change _ < 32; omega)
    exact ⟨c.addresses _ (.inl (.inr (.inr (.inr (.inl h))))),
      c.scalarRead _ h, .inl (.inr (.inr (.inr (.inl h))))⟩
  let m := mulMasked s
  let pick := !(scalarSelected s)
  have mask := mulMasked_effect s live
  have pathM := maskReplay c.wrapperCode text.wrapper pc live scalarGrant
  have mPC : m.rip = base + 430#64 := by rw [show m.rip = _ from mask.pc, pc, BitVec.add_assoc]; rfl
  have mSP : m.regs.get .rsp = c.cpu.regs.get .rsp - 440#64 := mask.stack.trans sp
  have ready : SelectLoopPlacement m pick :=
    ⟨mask.live, mPC ▸ (c.wrapperCode.code 430 (by decide +kernel)).1, mask.cursor,
      by cases h : scalarSelected s <;> simpa [pick, h] using mask.mask⟩
  have source : ReadBytes c.borrowed (m.regs.get .rsp) 256 := by
    intro j bound
    rw [c.workAddress mSP]
    have h := c.stackOffset (720+j) (by omega)
    exact ⟨c.addresses _ (.inr (.inl h)), c.stackRead _ h, .inr (.inl h)⟩
  have dest : WriteBytes c.borrowed (m.regs.get .rsp) 128 := by
    intro j bound
    rw [c.workAddress mSP]
    have h := c.stackOffset (720+j) (by omega)
    exact ⟨c.addresses _ (.inr (.inl h)), c.stackWrite _ h, .inl h⟩
  have pathS := selectReplay c.wrapperCode (pathM.keepsLoaded c.wrapperCode text.wrapper) mPC ready source dest 16 (by decide)
  let n := selectPrefix m 16
  have select := selectPrefix_effect m pick ready 16 (by decide)
  have nPC : n.rip = base + 463#64 := by rw [show n.rip = _ from select.pc, mPC, BitVec.add_assoc]; rfl
  have target : canonical (n.rip - 100#64) = true := by
    rw [nPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact (c.wrapperCode.code 363 (by decide +kernel)).1
  have pathL := latchReplay c.wrapperCode ((pathM.append pathS).keepsLoaded c.wrapperCode text.wrapper) nPC select.live
  have done := latch_effect n i select.live (select.index.trans (mask.index.trans idx)) target
  let out := run mulLatchCode n
  have path := pathM.append (pathS.append pathL)
  rw [pc, show m.rip = _ from mPC, mask.stack, show n.rip = _ from nPC] at path
  refine ⟨out, path, ⟨?_, done.2.2.2.2, done.2.2.2.1.trans (select.stack.trans mSP), ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [show out.rip = _ from done.1, nPC, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [show out.regs.get .r12 = _ from done.2.1, show n.regs.get .r12 = _ from select.index, mask.index, idx]
  · exact (latchKeeps select.live target .rbp (by decide)).trans
      ((select.preserves .rbp (by decide) (by decide) (by decide)).trans (mask.preserves .rbp (by decide) (by decide) (by decide)))
  · exact (latchKeeps select.live target .rbx (by decide)).trans
      ((select.preserves .rbx (by decide) (by decide) (by decide)).trans (mask.preserves .rbx (by decide) (by decide) (by decide)))
  · rw [c.accumulator mSP, c.doubled mSP]
    have h := selectionPoint m pick ready
    have mem : out.mem = n.mem := done.2.2.1
    have pointEq {u v : Cpu} (same : u.mem = v.mem) (p : Val) : pointAt u p = pointAt v p := by
      unfold pointAt
      rw [same]
    rw [pointEq mem, h, pointEq mask.memory]
    cases bit : scalarSelected s <;> simp [pick, bit]
  · intro p outside
    have accValid : (Child.output .add c.cpu).Valid :=
      slice_valid c.stackValid (by change 848 ≤ 1160; decide) (by decide)
    have delta := caller_outside_delta _ accValid p outside
    rw [c.accumulator mSP] at delta
    change 128 ≤ _ at delta
    change (byteView out.mem).read8 p = (byteView s.mem).read8 p
    rw [show out.mem = n.mem from done.2.2.1, show byteView n.mem = _ from select.memory]
    simp only [Arm64.Memory.read8, writeWords_outside _ _ _ 16 p (by omega : 16 * 8 ≤ _)]
    rw [mask.memory]

end Crypto.Ed25519.PointMul.X86_64
