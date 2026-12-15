import Proofs.Secp256k1PointMul.RISCVBlocks
import Proofs.Secp256k1PointAdd.RISCVInvoke
import Proofs.Secp256k1PointDouble.RISCVInvoke

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay Images Loaded checkFragment fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants execute observations)
open Crypto.Poly1305.RISCV64 (CodeGrants loaded aligned_add)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice disjoint_subsets)
open Crypto.P256.PointLoad.ARM64 (Readable Writable FieldOp)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open PointMulImage.RISCV64 (instructions doubleTarget addTarget)

set_option maxRecDepth 18500
set_option maxHeartbeats 10000000

inductive Child where
  | double
  | add

def Child.prefix : Child → List Op
  | .double => doubleArguments ++ [callDouble]
  | .add => addArguments ++ [callAdd]

def Child.start : Child → Nat
  | .double => 156
  | .add => 164

def Child.finish : Child → Nat
  | .double => 164
  | .add => 174

def Child.target : Child → Nat
  | .double => doubleTarget
  | .add => addTarget

def Child.outOffset : Child → Nat
  | .double => 96
  | .add => 0

def Child.entered (c : Child) (s : CPU) : CPU := execute c.prefix s

theorem Child.checked (c : Child) (base : Addr) :
    checkFragment (imagesAt base) .main c.start c.prefix = true := by
  cases c
  · change checkFragment (imagesAt 0) .main 156 Child.double.prefix = true
    decide +kernel
  · change checkFragment (imagesAt 0) .main 164 Child.add.prefix = true
    decide +kernel

theorem double_code : doubleArguments =
    [Crypto.X25519.Invert.RISCV64.scalar (.add 10 0 2) 2,
      Crypto.X25519.Invert.RISCV64.scalar (.addi 11 2 96) 2] := by decide +kernel

theorem add_code : addArguments =
    [Crypto.X25519.Invert.RISCV64.scalar (.addi 10 2 96) 2,
      Crypto.X25519.Invert.RISCV64.scalar (.addi 11 2 192) 2,
      Crypto.X25519.Invert.RISCV64.scalar (.add 12 0 2) 2] := by decide +kernel

structure ChildEntry (c : Child) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 c.target
  link : t.reg 1#5 = base + BitVec.ofNat 64 c.finish
  output : t.reg (match c with | .double => 11#5 | .add => 12#5) = s.reg 2#5 + BitVec.ofNat 64 c.outOffset
  first : t.reg 10#5 = s.reg 2#5 + (match c with | .double => 0#64 | .add => 96#64)
  second : c = .add → t.reg 11#5 = s.reg 2#5 + 192#64
  stack : t.reg 2#5 = s.reg 2#5
  scalar : t.reg 18#5 = s.reg 18#5
  index : t.reg 19#5 = s.reg 19#5
  destination : t.reg 9#5 = s.reg 9#5
  pool : t.reg 27#5 = s.reg 27#5
  memory : t.mem = s.mem

theorem Child.entry (c : Child) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.start) : ChildEntry c base s (c.entered s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Child.entered, Child.prefix, Child.target, Child.finish, Child.start,
      Child.outOffset, PointMulImage.RISCV64.doubleTarget, PointMulImage.RISCV64.addTarget,
      double_code, add_code, callDouble, callAdd, execute, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.aesCall,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.X25519.Invert.RISCV64.scalar, Crypto.Poly1305.RISCV64.scalar, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.reg, pc, BitVec.add_assoc]

theorem Child.replay (c : Child) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 c.start)
    (code : Loaded (imagesAt base) s.mem) (grants : CodeGrants instructions base s) :
    Replay (imagesAt base) s (observations c.prefix s) (c.entered s) := by
  have data (c : Child) (state : CPU) : DataGrants c.prefix state := by cases c <;> simp [Child.prefix,
    double_code, add_code, callDouble, callAdd, DataGrants, Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.aesCall,
    Crypto.RISCV64.Op.accesses]
  exact fragment_replay (c.checked base) pc code grants (data c s)

def workspace (s : CPU) : Region := stackRegion (s.reg 2#5 + 288#64) 880

def tableAt (base : Addr) : Region := ⟨base + 0xd98#64, 304⟩

structure Work (base : Addr) (s : CPU) : Prop where
  capacity : 592 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  readable : Readable s.mem (workspace s)
  writable : Writable s.mem (workspace s)
  table : Readable s.mem (tableAt base)
  tableAligned : (tableAt base).base.toNat % 8 = 0
  apart : (workspace s).Disjoint (tableAt base)
  primeWord : (readLimbs s.mem (tableAt base).base).value = PointAdd.prime
  inverseWord : (s.mem.read64 ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs s.mem ((tableAt base).base + 272#64)).value = PointAdd.coefficient.raw.val
  loaded : Loaded (imagesAt base) s.mem
  executable : ∀ i, CodeGrants ((imagesAt base).bytes i) ((imagesAt base).address i) s

private theorem workspace_base (s : CPU) : (workspace s).base = s.reg 2#5 - 592#64 := by
  change s.reg 2#5 + 288#64 - 880#64 = _
  bv_omega

private theorem slot (s : CPU) (off width : Nat) :
    regionSlice (workspace s) off width = ⟨s.reg 2#5 - 592#64 + BitVec.ofNat 64 off, width⟩ := by
  unfold regionSlice
  rw [workspace_base]

theorem read_slot {base : Addr} {s : CPU} (w : Work base s) (off width : Nat)
    (fits : off + width ≤ 880) : Readable s.mem (regionSlice (workspace s) off width) :=
  ⟨regionSlice_valid _ _ _ w.readable.valid fits, fun p hit =>
    w.readable.read p (regionSlice_inside _ _ _ w.readable.valid fits p hit)⟩

theorem write_slot {base : Addr} {s : CPU} (w : Work base s) (off width : Nat)
    (fits : off + width ≤ 880) : Writable s.mem (regionSlice (workspace s) off width) :=
  ⟨regionSlice_valid _ _ _ w.writable.valid fits, fun p hit =>
    w.writable.write p (regionSlice_inside _ _ _ w.writable.valid fits p hit)⟩

private theorem aligned8 {base : Addr} {s : CPU} (w : Work base s) : (s.reg 2#5).toNat % 8 = 0 := by
  have h := w.aligned
  omega

theorem Work.enter_double {base : Addr} {s : CPU} (w : Work base s)
    (pc : s.pc = base + 156#64) : PointDouble.RISCV64.Invocation (doubleBase base) (Child.double.entered s) := by
  let t := Child.double.entered s
  have e : ChildEntry .double base s t := Child.double.entry base s pc
  have input : PointDouble.RISCV64.inputBuffer t = regionSlice (workspace s) 592 96 := by
    unfold PointDouble.RISCV64.inputBuffer
    rw [e.first, slot, BitVec.sub_add_cancel]
    simp
  have output : PointDouble.RISCV64.outputBuffer t = regionSlice (workspace s) 688 96 := by
    unfold PointDouble.RISCV64.outputBuffer
    rw [e.output, slot]
    change (⟨s.reg 2#5 + 96#64, 96⟩ : Region) = ⟨s.reg 2#5 - 592#64 + 688#64, 96⟩
    congr 1
    bv_omega
  have stack : PointDouble.RISCV64.reserved t = regionSlice (workspace s) 160 432 := by
    unfold PointDouble.RISCV64.reserved stackRegion
    rw [e.stack, slot]
    change (⟨s.reg 2#5 - 432#64, 432⟩ : Region) = ⟨s.reg 2#5 - 592#64 + 160#64, 432⟩
    congr 1
    bv_omega
  have table : PointDouble.RISCV64.tableAt (doubleBase base) = tableAt base := by
    simp [PointDouble.RISCV64.tableAt, tableAt, doubleBase, doubleTarget, BitVec.add_assoc]
  refine ⟨e.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.stack]
    exact Nat.le_trans (by decide : 432 ≤ 592) w.capacity
  · rw [e.stack]; exact w.aligned
  · change (t.reg 10#5).toNat % 8 = 0
    rw [e.first]; exact aligned_add _ 0#64 (aligned8 w) (by decide)
  · change (t.reg 11#5).toNat % 8 = 0
    rw [e.output]
    exact aligned_add _ _ (aligned8 w) (by decide)
  · rw [table]; exact w.tableAligned
  · rw [input, e.memory]; exact read_slot w 592 96 (by decide)
  · rw [output, e.memory]; exact write_slot w 688 96 (by decide)
  · rw [stack, e.memory]; exact read_slot w 160 432 (by decide)
  · rw [stack, e.memory]; exact write_slot w 160 432 (by decide)
  · rw [table, e.memory]; exact w.table
  · rw [output, input]
    have rev := regionSlices_disjoint (workspace s) 592 96 688 96 w.readable.valid (by decide) (by change _ ≤ 880; decide)
    exact fun p h => rev p ⟨h.2,h.1⟩
  · rw [stack, input]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 880; decide)
  · rw [stack, output]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 880; decide)
  · rw [stack, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 880; decide)) (fun _ h => h)
  · rw [output, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 880; decide)) (fun _ h => h)
  · rw [table, e.memory]; exact w.primeWord
  · rw [table, e.memory]; exact w.inverseWord
  · rw [table, e.memory]; exact w.coefficientWord
  · intro j fit
    exact (congrArg UInt8.ofBitVec (congrArg (fun m : Arm64.Memory => m.read8 _) e.memory)).trans
      (w.loaded.bytes (Image.double .parent) j fit)
  · have access := w.executable (Image.double .parent)
    exact ⟨access.align, by rw [e.memory]; exact access.executable⟩
  · intro k j fit
    exact (congrArg UInt8.ofBitVec (congrArg (fun m : Arm64.Memory => m.read8 _) e.memory)).trans
      (w.loaded.bytes (Image.double (.field k)) j fit)
  · intro k
    have access := w.executable (Image.double (.field k))
    exact ⟨access.align, by rw [e.memory]; exact access.executable⟩

theorem Work.enter_add {base : Addr} {s : CPU} (w : Work base s)
    (pc : s.pc = base + 164#64) : PointAdd.RISCV64.Invocation (addBase base) (Child.add.entered s) := by
  let t := Child.add.entered s
  have e : ChildEntry .add base s t := Child.add.entry base s pc
  have input : PointAdd.RISCV64.inputBuffer t = regionSlice (workspace s) 688 96 := by
    unfold PointAdd.RISCV64.inputBuffer
    rw [e.first, slot]
    change (⟨s.reg 2#5 + 96#64, 96⟩ : Region) = ⟨s.reg 2#5 - 592#64 + 688#64, 96⟩
    congr 1
    bv_omega
  have second : PointAdd.RISCV64.secondBuffer t = regionSlice (workspace s) 784 96 := by
    unfold PointAdd.RISCV64.secondBuffer
    rw [e.second rfl, slot]
    congr 1
    bv_omega
  have output : PointAdd.RISCV64.outputBuffer t = regionSlice (workspace s) 592 96 := by
    unfold PointAdd.RISCV64.outputBuffer
    rw [e.output, slot, BitVec.sub_add_cancel]
    simp [Child.outOffset]
  have stack : PointAdd.RISCV64.reserved t = regionSlice (workspace s) 0 592 := by
    unfold PointAdd.RISCV64.reserved stackRegion
    rw [e.stack, slot]
    change (⟨s.reg 2#5 - 592#64, 592⟩ : Region) = ⟨s.reg 2#5 - 592#64 + 0#64, 592⟩
    congr 1
    bv_omega
  have table : PointAdd.RISCV64.tableAt (addBase base) = tableAt base := by
    simp [PointAdd.RISCV64.tableAt, tableAt, addBase, addTarget, BitVec.add_assoc]
  refine ⟨e.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.stack]
    exact Nat.le_trans (by decide : 592 ≤ 592) w.capacity
  · rw [e.stack]; exact w.aligned
  · change (t.reg 10#5).toNat % 8 = 0
    rw [e.first]; exact aligned_add _ 96#64 (aligned8 w) (by decide)
  · change (t.reg 11#5).toNat % 8 = 0
    rw [e.second rfl]
    exact aligned_add _ _ (aligned8 w) (by decide)
  · change (t.reg 12#5).toNat % 8 = 0
    rw [e.output]
    exact aligned_add _ _ (aligned8 w) (by decide)
  · rw [table]; exact w.tableAligned
  · rw [input, e.memory]; exact read_slot w 688 96 (by decide)
  · rw [second, e.memory]; exact read_slot w 784 96 (by decide)
  · rw [output, e.memory]; exact write_slot w 592 96 (by decide)
  · rw [stack, e.memory]; exact read_slot w 0 592 (by decide)
  · rw [stack, e.memory]; exact write_slot w 0 592 (by decide)
  · rw [table, e.memory]; exact w.table
  · rw [output, input]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 880; decide)
  · rw [output, second]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 880; decide)
  · rw [stack, input]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 880; decide)
  · rw [stack, second]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 880; decide)
  · rw [stack, output]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 880; decide)
  · rw [stack, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 880; decide)) (fun _ h => h)
  · rw [output, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 880; decide)) (fun _ h => h)
  · rw [table, e.memory]; exact w.primeWord
  · rw [table, e.memory]; exact w.inverseWord
  · rw [table, e.memory]; exact w.coefficientWord
  · intro j fit
    exact (congrArg UInt8.ofBitVec (congrArg (fun m : Arm64.Memory => m.read8 _) e.memory)).trans
      (w.loaded.bytes (Image.add .parent) j fit)
  · have access := w.executable (Image.add .parent)
    exact ⟨access.align, by rw [e.memory]; exact access.executable⟩
  · intro k j fit
    exact (congrArg UInt8.ofBitVec (congrArg (fun m : Arm64.Memory => m.read8 _) e.memory)).trans
      (w.loaded.bytes (Image.add (.field k)) j fit)
  · intro k
    have access := w.executable (Image.add (.field k))
    exact ⟨access.align, by rw [e.memory]; exact access.executable⟩

end Crypto.Secp256k1.PointMul.RISCV64
