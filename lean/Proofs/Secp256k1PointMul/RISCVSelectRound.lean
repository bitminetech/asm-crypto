import Proofs.Secp256k1PointMul.RISCVSelectPoint
import Proofs.Secp256k1PointMul.RISCVLatch

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.PointLoad.ARM64 (Readable)

attribute [local irreducible] execute selectPrefix

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def scalarRegion (s : CPU) : Region := ⟨s.reg 18#5, 32⟩

def scalarValue (s : CPU) : Nat := (readLimbs s.mem (scalarRegion s).base).value

structure WithScalar (s : CPU) : Prop where
  readable : Readable s.mem (scalarRegion s)
  aligned : (scalarRegion s).base.toNat % 8 = 0
  apart : (workspace s).Disjoint (scalarRegion s)

theorem WithScalar.read_word {s : CPU} (c : WithScalar s) (i : Fin 256) :
    (Access.read (scalarLimb s i) .double).permitted s.mem = true := by
  apply PointAdd.RISCV64.read64_granted _ _ c.readable c.aligned
  · omega
  · change 8 * (i.val / 64) + 8 ≤ 32
    have := i.isLt
    omega

def examined (s : CPU) := execute inspect s
def masked (s : CPU) := execute mask (examined s)
def chosen (s : CPU) := selectPrefix (masked s) 12
def selectRound (s : CPU) := execute latch (chosen s)

def selectRoundEvents (s : CPU) : List (List Access) :=
  ((observations inspect s ++ observations mask (examined s)) ++ selectTrace (masked s) 12) ++
    observations latch (chosen s)

structure RoundSelection (base : Addr) (s t : CPU) (i : Fin 256) : Prop where
  pc : t.pc = if 0 < i.val then base + 156#64 else base + 242#64
  value : accumulator t = if !(scalarValue s).testBit i.val then alternate s else accumulator s
  frame : RegisterFrame s t
  counter : t.reg 19#5 = s.reg 19#5 - 1#64
  outside : ∀ p, ¬(pointSlot s 0).Contains p → t.mem.cells p = s.mem.cells p

theorem select_round {base : Addr} {s : CPU} (w : Work base s) (scalar : WithScalar s) (i : Fin 256)
    (pc : s.pc = base + 174#64) (counter : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    Replay (imagesAt base) s (selectRoundEvents s) (selectRound s) ∧
      RoundSelection base s (selectRound s) i := by
  let e := examined s
  let m := masked s
  let o := chosen s
  let bit := !(scalarValue s).testBit i.val
  have read := scalar.read_word i
  have probe : Inspected s e i := inspect_effect s i counter
  have mask : Masked e m := mask_effect e
  have value : m.reg 5#5 = if bit then -1#64 else 0#64 := by rw [mask.value, probe.bit]; rfl
  have first := inspect_replay w pc i counter read
  have epc : e.pc = base + 190#64 := by rw [probe.pc, pc, BitVec.add_assoc]; rfl
  have eWork := w.after_replay first probe.frame.stack
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) probe.memory)
  have second := mask_replay eWork epc
  have mem : m.mem = s.mem := mask.memory.trans probe.memory
  have stack : m.reg 2#5 = s.reg 2#5 := mask.frame.stack.trans probe.frame.stack
  have mWork := eWork.after_replay second mask.frame.stack
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mask.memory)
  have mpc : m.pc = base + 198#64 := by rw [mask.pc, epc, BitVec.add_assoc]; rfl
  obtain ⟨third, selected⟩ := select_prefix m bit mWork mpc mask.cursor value 12 (by decide)
  have total := (first.append second).append third
  have oStack : o.reg 2#5 = s.reg 2#5 := selected.frame.stack.trans stack
  have oMemory (p : Addr) (away : ¬(pointSlot s 0).Contains p) :
      o.mem.cells p = s.mem.cells p := by
    have shape : pointSlot m 0 = pointSlot s 0 := by simp only [pointSlot, workspace, stack]
    have before : ¬(pointSlot m 0).Contains p := by rwa [shape]
    have step : (selectPrefix m 12).mem.cells p = m.mem.cells p :=
      select_outside (s := m) (bit := bit) mWork selected p before
    change (selectPrefix m 12).mem.cells p = s.mem.cells p
    rw [step, mem]
  have oWork := w.after_replay total oStack (fun p tbl => oMemory p (fun hit =>
    w.apart p ⟨regionSlice_inside _ 592 96 w.readable.valid (by change 688 ≤ 880; decide) p hit, tbl⟩))
  have opc : o.pc = base + 236#64 := by
    change (selectPrefix m 12).pc = _
    rw [selected.pc, mpc, BitVec.add_assoc]
    rfl
  have fourth := latch_replay oWork opc
  have ic : o.reg 19#5 = s.reg 19#5 := selected.index.trans (mask.counter.trans probe.counter)
  obtain ⟨endPC, dec, finalMem, regs⟩ := latch_effect o i (ic.trans counter)
  have endStack := regs 2#5 (by decide)
  have out : accumulator (selectRound s) = accumulator o := by
    change accumulator (execute latch o) = _
    unfold accumulator PointAdd.RISCV64.pointAt
    rw [endStack, finalMem]
  have old : accumulator m = accumulator s := by
    unfold accumulator PointAdd.RISCV64.pointAt
    rw [stack, mem]
  have replacement : alternate m = alternate s := by
    unfold alternate PointAdd.RISCV64.pointAt
    rw [stack, mem]
  refine ⟨total.append fourth, ⟨?_, ?_, ⟨endStack.trans oStack, ?_, ?_, ?_⟩, dec.trans (congrArg (· - 1#64) ic), ?_⟩⟩
  · change (execute latch o).pc = _
    rw [endPC, opc]
    split <;> bv_omega
  · rw [out, show accumulator o = if bit then alternate m else accumulator m from select_coordinates selected,
      replacement, old]
  · exact (regs _ (by decide)).trans (selected.frame.scalar.trans (mask.frame.scalar.trans probe.frame.scalar))
  · exact (regs _ (by decide)).trans (selected.frame.output.trans (mask.frame.output.trans probe.frame.output))
  · exact (regs _ (by decide)).trans (selected.frame.pool.trans (mask.frame.pool.trans probe.frame.pool))
  · exact fun p h => (congrArg (fun mem : Arm64.Memory => mem.cells p) finalMem).trans (oMemory p h)

end Crypto.Secp256k1.PointMul.RISCV64
