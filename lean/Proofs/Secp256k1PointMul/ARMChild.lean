import Proofs.Secp256k1PointMul.ARMReplay
import Proofs.Secp256k1PointAdd.ARMInvoke
import Proofs.Secp256k1PointDouble.ARMInvoke
import Proofs.BlsFpFromBytes64.ARMFrame

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice disjoint_subsets)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Secp256k1.PointAdd (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def traceWorkspace (s : State) : Region := stackRegion (s.sp + 288#64) 832

def constants (base : BitVec 64) : Region := ⟨base + 0xd50#64, 304⟩

structure Work (base : BitVec 64) (s : State) : Prop where
  active : s.status = .Running
  aligned : s.spAligned = true
  readable : Readable s.mem (traceWorkspace s)
  writable : Writable s.mem (traceWorkspace s)
  table : Readable s.mem (constants base)
  apart : (traceWorkspace s).Disjoint (constants base)
  loaded : ∀ i, (imageAt base i).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (constants base).base).value = PointAdd.prime
  inverseWord : (s.mem.read64 ((constants base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs s.mem ((constants base).base + 272#64)).value = PointAdd.coefficient.raw.val

private theorem workspace_base (s : State) : (traceWorkspace s).base = s.sp - 544#64 := by
  change s.sp + 288#64 - 832#64 = _
  bv_omega

private theorem slot (s : State) (off width : Nat) :
    regionSlice (traceWorkspace s) off width = ⟨s.sp - 544#64 + BitVec.ofNat 64 off, width⟩ := by
  unfold regionSlice
  rw [workspace_base]

theorem read_slot {base : BitVec 64} {s : State} (w : Work base s) (off width : Nat)
    (fits : off + width ≤ 832) : Readable s.mem (regionSlice (traceWorkspace s) off width) :=
  ⟨regionSlice_valid _ _ _ w.readable.valid fits, fun p hit =>
    w.readable.read p (regionSlice_inside _ _ _ w.readable.valid fits p hit)⟩

theorem write_slot {base : BitVec 64} {s : State} (w : Work base s) (off width : Nat)
    (fits : off + width ≤ 832) : Writable s.mem (regionSlice (traceWorkspace s) off width) :=
  ⟨regionSlice_valid _ _ _ w.writable.valid fits, fun p hit =>
    w.writable.write p (regionSlice_inside _ _ _ w.writable.valid fits p hit)⟩

theorem aligned_saves {s : State} (h : s.spAligned = true) :
    (s.sp - 96#64) &&& 15#64 = 0#64 := by
  have aligned := beq_iff_eq.mp h
  change s.sp &&& 15#64 = 0#64 at aligned
  exact Crypto.BlsFpFromBytes64.ARM64.aligned_sub _ _ aligned (by decide +kernel)

private theorem slot_aligned {s : State} (h : s.spAligned = true) (off : Nat) (ha : off % 8 = 0) :
    (s.sp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have a := beq_iff_eq.mp h
  change s.sp &&& 15#64 = 0#64 at a
  have b := congrArg BitVec.toNat a
  rw [BitVec.toNat_and, show (15#64).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at b
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  change s.sp.toNat % 16 = 0 at b
  omega

theorem Work.enter_double {base : BitVec 64} {s : State} (w : Work base s)
    (pc : s.pc = base + 160#64) : PointDouble.ARM64.Invocation (doubleBase base) (Child.double.entered s) := by
  let t := Child.double.entered s
  have e := Child.double.prepared (base := base) (s := s) pc
  have input : PointDouble.ARM64.inputBuffer t = regionSlice (traceWorkspace s) 544 96 := by
    unfold PointDouble.ARM64.inputBuffer
    rw [e.first, slot]
    change (⟨s.sp + 0#64, 96⟩ : Region) = ⟨s.sp - 544#64 + 544#64, 96⟩
    congr 1
    bv_omega
  have output : PointDouble.ARM64.outputBuffer t = regionSlice (traceWorkspace s) 640 96 := by
    unfold PointDouble.ARM64.outputBuffer
    rw [e.output, slot]
    change (⟨s.sp + 96#64, 96⟩ : Region) = ⟨s.sp - 544#64 + 640#64, 96⟩
    congr 1
    bv_omega
  have stack : PointDouble.ARM64.stackBuffer t = regionSlice (traceWorkspace s) 160 384 := by
    unfold PointDouble.ARM64.stackBuffer
    rw [e.stack, slot]
    congr 1
    bv_omega
  have table : PointDouble.ARM64.literals (doubleBase base) = constants base := by
    unfold PointDouble.ARM64.literals constants
    rw [(child_tables_agree base).1]
  refine ⟨e.pc, e.live.trans w.active, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,  ?_, ?_, ?_⟩
  · change (t.sp &&& 15#64 == 0#64) = true
    rw [e.stack]
    exact w.aligned
  · rw [e.stack]; exact aligned_saves w.aligned
  · rw [input, e.memory]; exact read_slot w 544 96 (by decide)
  · rw [output, e.memory]; exact write_slot w 640 96 (by decide)
  · rw [stack, e.memory]; exact read_slot w 160 384 (by decide)
  · rw [stack, e.memory]; exact write_slot w 160 384 (by decide)
  · rw [table, e.memory]; exact w.table
  · unfold PointDouble.ARM64.inputBuffer
    rw [e.first]
    exact slot_aligned w.aligned 0 (by decide)
  · unfold PointDouble.ARM64.outputBuffer
    rw [e.output]
    exact slot_aligned w.aligned 96 (by decide)
  · rw [output, input]
    have rev := regionSlices_disjoint (traceWorkspace s) 544 96 640 96 w.readable.valid (by decide) (by change _ ≤ 832; decide)
    exact fun p h => rev p ⟨h.2, h.1⟩
  · rw [stack, input]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 832; decide)
  · rw [stack, output]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 832; decide)
  · rw [stack, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 832; decide)) (fun _ h => h)
  · rw [output, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 832; decide)) (fun _ h => h)
  · intro r; rw [e.memory]; exact w.loaded (.double r)
  · rw [table, e.memory]; exact w.primeWord
  · rw [table, e.memory]; exact w.inverseWord
  · rw [table, e.memory]; exact w.coefficientWord

theorem Work.enter_add {base : BitVec 64} {s : State} (w : Work base s)
    (pc : s.pc = base + 172#64) : PointAdd.ARM64.Invocation (addBase base) (Child.add.entered s) := by
  let t := Child.add.entered s
  have e := Child.add.prepared (base := base) (s := s) pc
  have input : PointAdd.ARM64.inputBuffer t = regionSlice (traceWorkspace s) 640 96 := by
    unfold PointAdd.ARM64.inputBuffer
    rw [e.first, slot]
    change (⟨s.sp + 96#64, 96⟩ : Region) = ⟨s.sp - 544#64 + 640#64, 96⟩
    congr 1
    bv_omega
  have second : PointAdd.ARM64.secondBuffer t = regionSlice (traceWorkspace s) 736 96 := by
    unfold PointAdd.ARM64.secondBuffer
    rw [e.second rfl, slot]
    congr 1
    bv_omega
  have output : PointAdd.ARM64.outputBuffer t = regionSlice (traceWorkspace s) 544 96 := by
    unfold PointAdd.ARM64.outputBuffer
    rw [e.output, slot]
    change (⟨s.sp + 0#64, 96⟩ : Region) = ⟨s.sp - 544#64 + 544#64, 96⟩
    congr 1
    bv_omega
  have stack : PointAdd.ARM64.stackBuffer t = regionSlice (traceWorkspace s) 0 544 := by
    unfold PointAdd.ARM64.stackBuffer
    rw [e.stack, slot, BitVec.add_zero]
  have table : PointAdd.ARM64.literals (addBase base) = constants base := by
    unfold PointAdd.ARM64.literals constants
    rw [(child_tables_agree base).2]
  refine ⟨e.pc, e.live.trans w.active, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,  ?_, ?_, ?_, ?_, ?_⟩
  · change (t.sp &&& 15#64 == 0#64) = true
    rw [e.stack]
    exact w.aligned
  · rw [e.stack]; exact aligned_saves w.aligned
  · rw [input, e.memory]; exact read_slot w 640 96 (by decide)
  · rw [second, e.memory]; exact read_slot w 736 96 (by decide)
  · rw [output, e.memory]; exact write_slot w 544 96 (by decide)
  · rw [stack, e.memory]; exact read_slot w 0 544 (by decide)
  · rw [stack, e.memory]; exact write_slot w 0 544 (by decide)
  · rw [table, e.memory]; exact w.table
  · unfold PointAdd.ARM64.inputBuffer
    rw [e.first]
    exact slot_aligned w.aligned 96 (by decide)
  · unfold PointAdd.ARM64.secondBuffer
    rw [e.second rfl]
    exact slot_aligned w.aligned 192 (by decide)
  · unfold PointAdd.ARM64.outputBuffer
    rw [e.output]
    exact slot_aligned w.aligned 0 (by decide)
  · rw [output, input]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 832; decide)
  · rw [output, second]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 832; decide)
  · rw [stack, input]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 832; decide)
  · rw [stack, second]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 832; decide)
  · rw [stack, output]; exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 832; decide)
  · rw [stack, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 832; decide)) (fun _ h => h)
  · rw [output, table]; exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 832; decide)) (fun _ h => h)
  · intro r; rw [e.memory]; exact w.loaded (.add r)
  · rw [table, e.memory]; exact w.primeWord
  · rw [table, e.memory]; exact w.inverseWord
  · rw [table, e.memory]; exact w.coefficientWord

structure RoundRegisters (s t : State) : Prop where
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  scalar : t.readReg64 .x20 = s.readReg64 .x20
  counter : t.readReg64 .x21 = s.readReg64 .x21
  table : t.readReg64 .x28 = s.readReg64 .x28

theorem Child.keeps_registers (c : Child) (s : State) : RoundRegisters s (c.entered s) := by
  cases c <;> constructor <;> rfl

def accumulator (s : State) : PointAdd.Point Nat := PointAdd.ARM64.readPoint s s.sp
def alternate (s : State) : PointAdd.Point Nat := PointAdd.ARM64.readPoint s (s.sp + 96#64)
def copiedBase (s : State) : PointAdd.Point Nat := PointAdd.ARM64.readPoint s (s.sp + 192#64)

abbrev residues := PointAdd.ARM64.residues

def doublePoint (p : Point) : PointDouble.Point Montgomery := ⟨p.x, p.y, p.z⟩

def Child.outputOffset : Child → Nat
  | .double => 96
  | .add => 0

structure Returned (c : Child) (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (c.callOffset + 4)
  registers : RoundRegisters s t
  live : t.status = .Running
  success : t.readReg64 .x0 = 0#64
  outside : ∀ p, ¬(stackRegion s.sp 544).Contains p →
    ¬(Region.mk (s.sp + BitVec.ofNat 64 c.outputOffset) 96).Contains p →
    t.mem.cells p = s.mem.cells p

theorem Work.run_double {base : BitVec 64} {s : State} (w : Work base s) (point : Point)
    (pc : s.pc = base + 160#64) (input : accumulator s = residues point) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧ Returned .double base s t ∧
      alternate t = residues (double point) ∧ events.length ≤ 7640 ∧
      ∃ child, PointDouble.ARM64.Transcript (doubleBase base) (Child.double.entered s) child ∧
        events = Child.double.events s ++ child := by
  let entered := Child.double.entered s
  have e := Child.double.prepared (base := base) (s := s) pc
  have r := Child.double.keeps_registers s
  have source : PointDouble.ARM64.readPoint entered (PointDouble.ARM64.inputBuffer entered).base =
      PointDouble.ARM64.residues (doublePoint point) := by
    have common := congrArg (fun p : PointAdd.Point Nat => PointDouble.Point.mk p.x p.y p.z) input
    change (PointDouble.Point.mk _ _ _ : PointDouble.Point Nat) = _ at common
    unfold PointDouble.ARM64.inputBuffer PointDouble.ARM64.readPoint
    rw [e.first, BitVec.add_zero, e.memory]
    exact common
  obtain ⟨t, events, path, result, count, transcript⟩ :=
    PointDouble.ARM64.execute_invocation entered (w.enter_double pc) (doublePoint point) source
  have regs : RoundRegisters s t := ⟨result.stack.trans r.stack, (result.registers 2).trans r.output,
    (result.registers 3).trans r.scalar, (result.registers 4).trans r.counter, (result.registers 11).trans r.table⟩
  have ret : Returned .double base s t := by
    refine ⟨result.returns.trans e.link, regs, result.live, result.success, ?_⟩
    intro address away notOut
    have stackS : PointDouble.ARM64.stackBuffer entered =
        regionSlice (stackRegion s.sp 544) 160 384 := by
      unfold PointDouble.ARM64.stackBuffer
      rw [e.stack, stackRegion_slice _ _ _ _ (by decide)]
    have noStack : ¬(PointDouble.ARM64.stackBuffer entered).Contains address := by
      rw [stackS]
      exact fun hit => away (regionSlice_inside _ _ _ (by
        have valid := w.readable.valid
        unfold traceWorkspace at valid
        rw [show stackRegion (s.sp + 288#64) 832 = ⟨s.sp - 544#64, 832⟩ from by
          change (⟨_, _⟩ : Region) = ⟨_, _⟩
          congr 1
          bv_omega] at valid
        exact Nat.le_trans (by omega : (s.sp - 544#64).toNat + 544 ≤ (s.sp - 544#64).toNat + 832) valid)
        (by change 160 + 384 ≤ 544; decide) _ hit)
    have noOut : ¬(PointDouble.ARM64.outputBuffer entered).Contains address := by
      unfold PointDouble.ARM64.outputBuffer
      rw [e.output]
      exact notOut
    exact (result.frame address noStack noOut).trans (congrArg (fun m : Memory => m.cells address) e.memory)
  have out : alternate t = residues (double point) := by
    have value := congrArg (fun p : PointDouble.Point Nat => PointAdd.Point.mk p.x p.y p.z) result.output
    have addr : (PointDouble.ARM64.outputBuffer entered).base = s.sp + 96#64 := e.output
    rw [addr] at value
    rw [alternate, regs.stack]
    exact value
  have before := Child.double.entered_replay pc (w.loaded .main) w.active
  have path' := before.append (embed_double (base := base) path)
  refine ⟨t, _, path', ret, out, ?_, events, transcript, rfl⟩
  rw [List.length_append, show (Child.double.events s).length = 3 from rfl]
  omega

theorem Work.run_add {base : BitVec 64} {s : State} (w : Work base s) (first second : Point)
    (pc : s.pc = base + 172#64) (left : alternate s = residues first)
    (right : copiedBase s = residues second) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧ Returned .add base s t ∧
      accumulator t = residues (PointAdd.reference first second) ∧ events.length ≤ 9666 ∧
      ∃ child, PointAdd.ARM64.Transcript (addBase base) (Child.add.entered s) child ∧
        events = Child.add.events s ++ child := by
  let entered := Child.add.entered s
  have e := Child.add.prepared (base := base) (s := s) pc
  have r := Child.add.keeps_registers s
  have left' : PointAdd.ARM64.readPoint entered (PointAdd.ARM64.inputBuffer entered).base = residues first := by
    unfold PointAdd.ARM64.inputBuffer PointAdd.ARM64.readPoint
    rw [e.first, e.memory]
    exact left
  have right' : PointAdd.ARM64.readPoint entered (PointAdd.ARM64.secondBuffer entered).base = residues second := by
    unfold PointAdd.ARM64.secondBuffer PointAdd.ARM64.readPoint
    rw [e.second rfl, e.memory]
    exact right
  obtain ⟨t, events, path, result, count, transcript⟩ :=
    PointAdd.ARM64.execute_invocation entered (w.enter_add pc) first second left' right'
  have regs : RoundRegisters s t := ⟨result.stack.trans r.stack, (result.registers 2).trans r.output,
    (result.registers 3).trans r.scalar, (result.registers 4).trans r.counter, (result.registers 11).trans r.table⟩
  have ret : Returned .add base s t := by
    refine ⟨result.returns.trans e.link, regs, result.live, result.success, ?_⟩
    intro address away notOut
    have noStack : ¬(PointAdd.ARM64.stackBuffer entered).Contains address := by
      unfold PointAdd.ARM64.stackBuffer stackRegion at *
      rwa [e.stack]
    have noOut : ¬(PointAdd.ARM64.outputBuffer entered).Contains address := by
      unfold PointAdd.ARM64.outputBuffer
      rw [e.output]
      exact notOut
    exact (result.frame address noStack noOut).trans (congrArg (fun m : Memory => m.cells address) e.memory)
  have out : accumulator t = residues (PointAdd.reference first second) := by
    have addr : (PointAdd.ARM64.outputBuffer entered).base = s.sp := by
      change entered.readReg64 .x2 = _
      rw [e.output, BitVec.add_zero]
    rw [accumulator, regs.stack, ← addr]
    exact result.output
  have before := Child.add.entered_replay pc (w.loaded .main) w.active
  have path' := before.append (embed_add (base := base) path)
  refine ⟨t, _, path', ret, out, ?_, events, transcript, rfl⟩
  rw [List.length_append, show (Child.add.events s).length = 4 from rfl]
  omega

end Crypto.Secp256k1.PointMul.ARM64
