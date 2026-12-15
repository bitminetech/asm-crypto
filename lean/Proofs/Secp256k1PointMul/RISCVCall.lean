import Proofs.Secp256k1PointMul.RISCVChildView

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice stackRegion stackRegion_slice)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 17000
set_option maxHeartbeats 10000000

abbrev residues := PointAdd.RISCV64.residues

def accumulator (s : CPU) : PointAdd.Point Nat := PointAdd.RISCV64.pointAt s (s.reg 2#5)
def alternate (s : CPU) : PointAdd.Point Nat := PointAdd.RISCV64.pointAt s (s.reg 2#5 + 96#64)
def copiedBase (s : CPU) : PointAdd.Point Nat := PointAdd.RISCV64.pointAt s (s.reg 2#5 + 192#64)

def nestedArea (s : CPU) : Region := stackRegion (s.reg 2#5) 592

structure Returned (base : Addr) (c : Child) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 c.finish
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5
  scalar : t.reg 18#5 = s.reg 18#5
  counter : t.reg 19#5 = s.reg 19#5
  pool : t.reg 27#5 = s.reg 27#5
  success : t.reg 10 = 0
  outside : ∀ p, ¬(nestedArea s).Contains p →
    ¬(Region.mk (s.reg 2#5 + BitVec.ofNat 64 c.outOffset) 96).Contains p → t.mem.cells p = s.mem.cells p

theorem Work.run_double {base : Addr} {s : CPU} (w : Work base s) (point : Point)
    (pc : s.pc = base + 156#64) (input : accumulator s = residues point)
    (valid : ∀ r, (PointDouble.RISCV64.codeRegion (doubleBase base) r).Valid)
    (even : (base + 164#64) &&& ~~~(1#64) = base + 164#64) :
    ∃ t last, Replay (imagesAt base) s (observations Child.double.prefix s ++
        PointDouble.RISCV64.invocationTrace
          (view (PointDouble.RISCV64.borrowScope (doubleBase base) (Child.double.entered s))
            (Child.double.entered s)) last) t ∧
      Returned base .double s t ∧ alternate t = residues (double point) ∧
      DoubleData base (view (PointDouble.RISCV64.borrowScope (doubleBase base) (Child.double.entered s))
        (Child.double.entered s)) last := by
  let e := Child.double.entered s
  let p : PointDouble.Point Montgomery := ⟨point.x, point.y, point.z⟩
  have entry : ChildEntry .double base s e := Child.double.entry base s pc
  have raw : PointDouble.RISCV64.pointAt e (e.reg 10#5) = PointDouble.RISCV64.residues p := by
    unfold PointDouble.RISCV64.pointAt
    rw [entry.first, BitVec.add_zero, entry.memory]
    exact congrArg (fun p : PointAdd.Point Nat => (⟨p.x,p.y,p.z⟩ : PointDouble.Point Nat)) input
  have link : e.reg 1#5 &&& ~~~(1#64) = e.reg 1#5 := by
    rw [entry.link]
    exact even
  obtain ⟨out, last, call, result, frame, data⟩ := execute_double (w.enter_double pc) p raw valid link
  have head := Child.double.replay pc w.loaded (w.executable .main)
  have stack := result.stack.trans entry.stack
  refine ⟨out, last, head.append call, ⟨result.returns.trans entry.link, stack, ?_, ?_, ?_, ?_, result.success, ?_⟩, ?_, data⟩
  · exact (result.restored 2).trans entry.destination
  · exact (result.restored 3).trans entry.scalar
  · exact (result.restored 4).trans entry.index
  · exact (result.restored 12).trans entry.pool
  · intro p inner outer
    have below : ¬(PointDouble.RISCV64.reserved e).Contains p := by
      unfold PointDouble.RISCV64.reserved
      rw [entry.stack]
      have area : stackRegion (s.reg 2#5) 432 = regionSlice (workspace s) 160 432 := by
        unfold workspace
        rw [stackRegion_slice _ _ _ _ (by decide)]
        change (⟨s.reg 2#5 - 432#64, 432⟩ : Region) = ⟨s.reg 2#5 + 288#64 - 720#64, 432⟩
        congr 1
        bv_omega
      have whole : nestedArea s = regionSlice (workspace s) 0 592 := by
        unfold nestedArea workspace
        rw [stackRegion_slice _ _ _ _ (by decide)]
        change (⟨s.reg 2#5 - 592#64, 592⟩ : Region) = ⟨s.reg 2#5 + 288#64 - 880#64, 592⟩
        congr 1
        bv_omega
      rw [area]
      rw [whole] at inner
      exact fun hit => inner (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ w.readable.valid
        (by decide) (by decide) (by change 0 + 592 ≤ 880; decide) p hit)
    have target : ¬(PointDouble.RISCV64.outputBuffer e).Contains p := by
      unfold PointDouble.RISCV64.outputBuffer
      rw [entry.output]
      exact outer
    exact (frame p (fun hit => hit.elim below target)).trans (congrArg (fun m : Arm64.Memory => m.cells p) entry.memory)
  · have value := congrArg (fun p : PointDouble.Point Nat => (⟨p.x,p.y,p.z⟩ : PointAdd.Point Nat)) result.value
    rw [entry.output] at value
    rw [alternate, stack]
    exact value

theorem Work.run_add {base : Addr} {s : CPU} (w : Work base s) (point q : Point)
    (pc : s.pc = base + 164#64) (input : alternate s = residues point) (other : copiedBase s = residues q)
    (valid : ∀ r, (PointAdd.RISCV64.codeRegion (addBase base) r).Valid)
    (even : (base + 174#64) &&& ~~~(1#64) = base + 174#64) :
    ∃ t last, Replay (imagesAt base) s (observations Child.add.prefix s ++
        PointAdd.RISCV64.invocationTrace
          (view (PointAdd.RISCV64.borrowScope (addBase base) (Child.add.entered s))
            (Child.add.entered s)) last) t ∧
      Returned base .add s t ∧ accumulator t = residues (PointAdd.reference point q) ∧
      AddData base (view (PointAdd.RISCV64.borrowScope (addBase base) (Child.add.entered s))
        (Child.add.entered s)) last := by
  let e := Child.add.entered s
  have entry : ChildEntry .add base s e := Child.add.entry base s pc
  have raw : PointAdd.RISCV64.pointAt e (e.reg 10#5) = residues point := by
    unfold PointAdd.RISCV64.pointAt
    rw [entry.first, entry.memory]
    exact input
  have raw2 : PointAdd.RISCV64.pointAt e (e.reg 11#5) = residues q := by
    unfold PointAdd.RISCV64.pointAt
    rw [entry.second rfl, entry.memory]
    exact other
  have link : e.reg 1#5 &&& ~~~(1#64) = e.reg 1#5 := by
    rw [entry.link]
    exact even
  obtain ⟨out, last, call, result, frame, data⟩ := execute_add (w.enter_add pc) point q raw raw2 valid link
  have head := Child.add.replay pc w.loaded (w.executable .main)
  have stack := result.stack.trans entry.stack
  refine ⟨out, last, head.append call, ⟨result.returns.trans entry.link, stack, ?_, ?_, ?_, ?_, result.success, ?_⟩, ?_, data⟩
  · exact (result.restored 2).trans entry.destination
  · exact (result.restored 3).trans entry.scalar
  · exact (result.restored 4).trans entry.index
  · exact (result.restored 12).trans entry.pool
  · intro p inner outer
    have below : ¬(PointAdd.RISCV64.reserved e).Contains p := by
      unfold PointAdd.RISCV64.reserved
      rw [entry.stack]
      exact inner
    have target : ¬(PointAdd.RISCV64.outputBuffer e).Contains p := by
      unfold PointAdd.RISCV64.outputBuffer
      rw [entry.output]
      exact outer
    exact (frame p (fun hit => hit.elim below target)).trans (congrArg (fun m : Arm64.Memory => m.cells p) entry.memory)
  · have value := result.value
    unfold accumulator
    rw [stack]
    rw [entry.output, show BitVec.ofNat 64 Child.add.outOffset = 0#64 from rfl, BitVec.add_zero] at value
    exact value

end Crypto.Secp256k1.PointMul.RISCV64
