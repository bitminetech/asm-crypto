import Proofs.Secp256k1PointMul.X86SelectPoint
import Proofs.Secp256k1PointMul.X86Latch

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.X86_64 (DataByte Event byteView)
open Crypto.Baseline (Authority Region)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (Readable)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def scalarRegion (s : Cpu) : Region := ⟨s.regs.get .rbp, 32⟩
def scalarValue (s : Cpu) : Nat := (readLimbs s.mem (scalarRegion s).base).value

structure WithScalar (a : Authority) (s : Cpu) : Prop where
  readable : Readable a (scalarRegion s)
  apart : (workspace s).Disjoint (scalarRegion s)

theorem WithScalar.read_word {a : Authority} {s : Cpu} (c : WithScalar a s) (i : Fin 256) :
    ∀ p, DataByte ⟨false, scalarLimb s i, 8⟩ p → canonical p = true ∧ a.readable p := by
  rintro _ ⟨j, bound, rfl⟩
  apply c.readable.grant
  change (scalarRegion s).Contains ((scalarRegion s).base + BitVec.ofNat 64 (8 * (i.val / 64)) + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.readable.valid
  change 8 * (i.val / 64) + j < 32
  change j < 8 at bound
  have := i.isLt
  omega

def examined (s : Cpu) := execute inspect s
def masked (s : Cpu) := execute mask (examined s)
def chosen (s : Cpu) := selectPrefix (masked s) 12
def selectRound (s : Cpu) := execute latch (chosen s)

def selectRoundEvents (s : Cpu) : List Event :=
  ((parentTrace inspect s ++ parentTrace mask (examined s)) ++ selectTrace (masked s) 12) ++ parentTrace latch (chosen s)

structure RegisterFrame (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  scalar : t.regs.get .rbp = s.regs.get .rbp
  pool : t.regs.get .r15 = s.regs.get .r15

structure RoundSelection (base : Val) (s t : Cpu) (i : Fin 256) : Prop where
  pc : t.rip = if 0 < i.val then base + 286#64 else base + 378#64
  value : accumulator t = if !(scalarValue s).testBit i.val then alternate s else accumulator s
  frame : RegisterFrame s t
  counter : t.regs.get .r12 = s.regs.get .r12 - 1#64
  live : t.ms = none
  outside : ∀ p, ¬(firstSlot .double s).Contains p → t.mem.read p = s.mem.read p

theorem select_round {base : Val} {a : Authority} {s : Cpu} (w : Work base a s) (scalar : WithScalar a s)
    (i : Fin 256) (pc : s.rip = base + 318#64) (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    LinkedReplay (family base) a s (selectRoundEvents s) (selectRound s) ∧
      RoundSelection base s (selectRound s) i := by
  let e := examined s
  let m := masked s
  let o := chosen s
  let bit := !(scalarValue s).testBit i.val
  have read := scalar.read_word i
  have probe : Inspected s e i := inspect_effect s i w.live counter (read _ ⟨0, by change 0 < 8; decide, by simp⟩).1
    (read _ ⟨7, by change 7 < 8; decide, rfl⟩).1
  have mask : Masked e m := mask_effect e probe.live
  have value : m.regs.get .rax = if bit then -1#64 else 0#64 := by
    rw [mask.mask, probe.value]
    rfl
  have first := inspect_replay w pc i counter read
  have epc : e.rip = base + 336#64 := by rw [probe.pc, pc, BitVec.add_assoc]; rfl
  have eWork := w.after_replay first (probe.keeps _ (by decide) (by decide)) probe.live
  have second := mask_replay eWork epc
  have mem : m.mem = s.mem := mask.memory.trans probe.memory
  have kept (r : GPR) (x : r ≠ .rax) (y : r ≠ .rcx) : m.regs.get r = s.regs.get r :=
    (mask.keeps r x y).trans (probe.keeps r x y)
  have stack : m.regs.get .rsp = s.regs.get .rsp := kept _ (by decide) (by decide)
  have mWork := eWork.after_replay second (mask.keeps _ (by decide) (by decide)) mask.live
  have mpc : m.rip = base + 344#64 := by rw [mask.pc, epc, BitVec.add_assoc]; rfl
  obtain ⟨third, selected⟩ := select_prefix m bit mWork mpc mask.cursor value 12 (by decide)
  have total := (first.append second).append third
  have oReg (r : GPR) (ra : r ≠ .rax) (rc : r ≠ .rcx) (rd : r ≠ .rdx) (rs : r ≠ .rsi) :
      o.regs.get r = s.regs.get r := (selected.frame r rd rs rc).trans (kept r ra rc)
  have oStack := oReg .rsp (by decide) (by decide) (by decide) (by decide)
  have oWork := w.after_replay total oStack selected.live
  have opc : o.rip = base + 373#64 := by
    change (selectPrefix m 12).rip = _
    rw [selected.pc, mpc, BitVec.add_assoc]
    rfl
  have oc : o.regs.get .r12 = s.regs.get .r12 := oReg _ (by decide) (by decide) (by decide) (by decide)
  have fourth := latch_replay oWork opc i (oc.trans counter)
  have canon : canonical (o.rip - 87#64) = true := by
    rw [opc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact w.addr 286 (by decide)
  have endView := latch_effect o i selected.live (oc.trans counter) canon
  have finalReg (r : GPR) (ra : r ≠ .rax) (rc : r ≠ .rcx) (rd : r ≠ .rdx) (rs : r ≠ .rsi) (ri : r ≠ .r12) :
      (selectRound s).regs.get r = s.regs.get r := (endView.frame r ri).trans (oReg r ra rc rd rs)
  have out : accumulator (selectRound s) = accumulator o := by
    change accumulator (execute latch o) = _
    unfold accumulator PointAdd.X86_64.pointAt
    rw [endView.frame _ (by decide), endView.memory]
  have old : accumulator m = accumulator s := by unfold accumulator PointAdd.X86_64.pointAt; rw [stack, mem]
  have replacement : alternate m = alternate s := by unfold alternate PointAdd.X86_64.pointAt; rw [stack, mem]
  refine ⟨total.append fourth, ⟨?_, ?_, ⟨finalReg _ (by decide) (by decide) (by decide) (by decide) (by decide),
    finalReg _ (by decide) (by decide) (by decide) (by decide) (by decide),
    finalReg _ (by decide) (by decide) (by decide) (by decide) (by decide),
    finalReg _ (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    endView.index.trans (congrArg (· - 1#64) oc), endView.live, ?_⟩⟩
  · change (execute latch o).rip = _
    rw [endView.pc, opc]
    split <;> bv_omega
  · rw [out, show accumulator o = if bit then alternate m else accumulator m from select_coordinates selected,
      replacement, old]
  · intro p away
    have shape : firstSlot .double m = firstSlot .double s := by simp only [firstSlot, workspace, stack]
    have outside : ¬(firstSlot .double m).Contains p := by rwa [shape]
    have unchanged := select_outside mWork selected p outside
    change (execute latch o).mem.read p = s.mem.read p
    rw [endView.memory]
    exact unchanged.trans (congrArg (fun mem : Mem => mem.read p) mem)

end Crypto.Secp256k1.PointMul.X86_64
