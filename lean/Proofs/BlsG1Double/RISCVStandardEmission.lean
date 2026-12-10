import Proofs.BlsG1Double.RISCVStandardLoopPath
import Proofs.BlsG1Double.Output

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_zero reg_advance pc_advance pc_put)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp12Conjugate (slice slice_valid)
open Crypto.AES128CTR.RISCV64 (DataGrants observations FixedOperands run_core)

def scanStart (s : CPU) := execute testArgs s
def scanned (s : CPU) := loop testCycle 6 (scanStart s)
def selectionStart (s : CPU) := execute selectArgs (scanned s)
def emitted (s : CPU) := loop selectCycle 18 (selectionStart s)

structure ScanStart (s t : CPU) : Prop where
  memory : t.mem = s.mem
  cursor : t.reg 29#5 = s.reg 18#5+96#64
  count : t.reg 7#5 = 6#64
  acc : t.reg 5#5 = 0#64
  pc : t.pc = s.pc+8#64

theorem scan_setup (s : CPU) : ScanStart s (scanStart s) := by
  constructor <;>
    simp [scanStart, testArgs, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, reg_zero, pc_advance, pc_put, BitVec.add_assoc]

structure SelectorSetup (s t : CPU) : Prop where
  mem : t.mem = s.mem
  source : t.reg 29#5 = s.reg 18#5
  destination : t.reg 30#5 = s.reg 9#5
  output : t.reg 31#5 = s.reg 2#5+336#64
  count : t.reg 7#5 = 18#64
  acc : t.reg 5#5 = mask (s.reg 5#5)
  pc : t.pc = s.pc+18#64

def keepsPointers (ops : List Op) : Bool :=
  (aesOps ops).all (fun op => ([2#5,9#5,18#5] : List Reg).all (fun r => decide (op.registerTarget ≠ some r)))

theorem phase_regs {ops : List Op} (s : CPU) (checked : keepsPointers ops = true)
    (r : Reg) (member : r ∈ ([2#5,9#5,18#5] : List Reg)) :
    (execute ops s).reg r = s.reg r := by
  rw [← run_core ops s]
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op here
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked op here) r member)

theorem selector_setup (s : CPU) : SelectorSetup s (execute selectArgs s) := by
  let rest : List Op := [scalar (.add 29 0 18) 2, scalar (.add 30 0 9) 2,
    scalar (.addi 31 2 336#64) 4, scalar (.addi 7 0 18#64) 2]
  have split : selectArgs = makeMask ++ rest := rfl
  rw [split,Crypto.Poly1305.RISCV64.execute_append]
  let t := execute makeMask s
  have bit : t.reg 5#5 = mask (s.reg 5#5) := make_mask s
  have unchanged (r : Reg) (within : r ∈ ([2#5,9#5,18#5] : List Reg)) :
      t.reg r = s.reg r := phase_regs s (by decide +kernel) r within
  have headPC : t.pc = s.pc+8#64 := by
    simp [t, makeMask, execute, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, BitVec.add_assoc]
  have headMem : t.mem = s.mem := rfl
  change SelectorSetup s (execute rest t)
  constructor <;>
    simp [rest, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, reg_advance, reg_zero, pc_advance, pc_put, BitVec.add_assoc, headPC, headMem, bit,
      unchanged 2#5 (by decide), unchanged 9#5 (by decide), unchanged 18#5 (by decide), reg_zero t]
  exact reg_zero t


theorem scan_regs (s : CPU) (n : Nat) (r : Reg) (member : r ∈ ([2#5,9#5,18#5] : List Reg)) :
    (loop testCycle n (scanStart s)).reg r = s.reg r := by
  induction n with
  | zero => exact phase_regs s (by decide +kernel) r member
  | succ n ih =>
    exact (phase_regs (loop testCycle n (scanStart s)) (by decide +kernel) r member).trans ih

theorem selection_stack (s : CPU) (n : Nat) :
    (loop selectCycle n (selectionStart s)).reg 2#5 = s.reg 2#5 := by
  induction n with
  | zero => exact (phase_regs (scanned s) (by decide +kernel) 2#5 (by decide)).trans (scan_regs s 6 2#5 (by decide))
  | succ n ih =>
    exact (phase_regs (loop selectCycle n (selectionStart s)) (by decide +kernel) 2#5 (by decide)).trans ih

private theorem computed_region {base : Addr} (c : Invocation base) :
    pointRegion (computedBase (layout c.cpu)) = slice (workRegion (layout c.cpu)) 336 144 := rfl

structure Emission {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  memory : (emitted s).mem = selectMemory s.mem (layout c.cpu).destination (layout c.cpu).source
    (computedBase (layout c.cpu)) (inputValue (layout c.cpu) s.mem 2 == 0) 18
  sp : (emitted s).reg 2#5 = (layout c.cpu).work
  pc : (emitted s).pc = c.cpu.pc+350#64
  placed : Placed c.cpu (emitted s)
  path : Path c.cpu s
    (observations (aesOps testArgs) s ++ loopEvents testCycle (scanStart s) 6 ++
    observations (aesOps selectArgs) (scanned s) ++ loopEvents selectCycle (selectionStart s) 18) (emitted s)

private theorem zero_reduce (w : Words) : w.orReduce = 0 ↔ w.value = 0 := by
  have orZero (a b : BitVec 64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := BitVec.or_eq_zero_iff
  simp only [Words.orReduce, orZero, and_assoc]
  simp only [← BitVec.toNat_inj]
  change (w.w0.toNat = 0 ∧ w.w1.toNat = 0 ∧ w.w2.toNat = 0 ∧ w.w3.toNat = 0 ∧
    w.w4.toNat = 0 ∧ w.w5.toNat = 0) ↔ w.value = 0
  simp only [Words.value, Crypto.X25519.Add.B, Nat.reducePow]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    simp [h0, h1, h2, h3, h4, h5]
  · intro h
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem emission {base : Addr} (c : Invocation base) {s : CPU}
    (atTail : AtWrapper c.cpu s 272) (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    Emission c s := by
  let scan := scanStart s
  let test := scanned s
  let pick := selectionStart s
  have args := scan_setup s
  have pcScan : scan.pc = c.cpu.pc+280#64 := by
    rw [show scan.pc = s.pc+8#64 from args.pc,atTail.pc,BitVec.add_assoc]; rfl
  have first := fragment_path atTail.placed atTail.pc wrapper_sites.2.1 (DataGrants.no_memory _ _ rfl)
  have traceScan : Path c.cpu scan (loopEvents testCycle scan 6) test := by
    apply loop_path (first.keeps_placed atTail.placed) wrapper_sites.2.2.1 6
    · intro n ni
      have step := (scan_loop scan args.count n (by omega)).2
      rw [if_neg (by omega)] at step
      exact step.trans pcScan
    · intro n ni
      have seen := (scan_loop scan args.count n (by omega)).1
      change DataGrants (aesOps testCycle) (loop testCycle n scan)
      apply test_grants
      have source : s.reg 18#5 = (layout c.cpu).source := atTail.source
      rw [seen.cursor,seen.memory,args.memory,args.cursor,source]
      rw [show 96#64 = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (atTail.windows .mul).source (96+8*n) (by omega) (by change 96+8*n+8 ≤ 144; omega)
  have testMemory : test.mem = s.mem := (scan_loop scan args.count 6 (by decide)).1.memory.trans args.memory
  have testPC : test.pc = c.cpu.pc+296#64 := by
    have loopPC := (scan_loop scan args.count 6 (by decide)).2
    rw [if_pos rfl,pcScan,BitVec.add_assoc] at loopPC
    exact loopPC
  have reduced : test.reg 5#5 = (readWords s.mem ((layout c.cpu).source+96#64)).orReduce := by
    have outcome := complete_scan scan args.count args.acc
    have source : s.reg 18#5 = (layout c.cpu).source := atTail.source
    rw [args.memory,args.cursor,source] at outcome
    exact outcome
  have setup := selector_setup test
  have src : pick.reg 29#5 = (layout c.cpu).source :=
    setup.source.trans ((scan_regs s 6 18#5 (by decide)).trans atTail.source)
  have dst : pick.reg 30#5 = (layout c.cpu).destination :=
    setup.destination.trans ((scan_regs s 6 9#5 (by decide)).trans atTail.output)
  have tmp : pick.reg 31#5 = computedBase (layout c.cpu) := by
    have sp : test.reg 2#5 = (layout c.cpu).work := (scan_regs s 6 2#5 (by decide)).trans atTail.stack
    rw [show pick.reg 31#5 = test.reg 2#5+336#64 from setup.output,sp]
    rfl
  have setupGrants : DataGrants (aesOps selectArgs) test := ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have phase2 := fragment_path (traceScan.keeps_placed (first.keeps_placed atTail.placed))
    testPC wrapper_sites.2.2.2.1 setupGrants
  have pcPick : pick.pc = c.cpu.pc+314#64 := by
    rw [show pick.pc = test.pc+18#64 from setup.pc,testPC,BitVec.add_assoc]; rfl
  have code := wrapper_sites.2.2.2.2.1
  have valid := layout_valid c
  have good : (pointRegion (computedBase (layout c.cpu))).Valid := by
    rw [computed_region c]
    exact slice_valid _ 336 144 valid.work (by change 480 ≤ 480; decide) (by decide)
  have apart : (pointRegion (layout c.cpu).destination).Disjoint (pointRegion (computedBase (layout c.cpu))) := by
    intro p both
    apply c.stackOutput p ⟨?_, both.1⟩
    have inside : (workRegion (layout c.cpu)).Contains p := by
      rw [computed_region c] at both
      exact Crypto.BlsFp12Conjugate.slice_inside _ 336 144 valid.work
        (by change 480 ≤ 480; decide) (by decide) _ both.2
    rw [work_slice] at inside
    exact Crypto.BlsFp12Conjugate.slice_inside _ 80 480 c.stackValid
      (by change 560 ≤ 672; decide) (by decide) _ inside
  have shape (n : Nat) (fits : n ≤ 18) := select_loop pick setup.count (test.reg 5#5) setup.acc
    (by rw [dst]; exact c.outputValid) (by rw [src]; exact c.sourceValid) (by rw [tmp]; exact good)
    (by rw [src,dst]; exact c.aliases) (by rw [tmp,dst]; exact apart) n fits
  have pickMem : pick.mem = s.mem := setup.mem.trans testMemory
  let pointPerm := fun a (allowed : a.permitted s.mem = true) =>
    phase2.keeps_grant a (traceScan.keeps_grant a (first.keeps_grant a allowed))
  have placement := phase2.keeps_placed (traceScan.keeps_placed (first.keeps_placed atTail.placed))
  have selectPath (n : Nat) (fits : n ≤ 18) : Path c.cpu pick (loopEvents selectCycle pick n) (loop selectCycle n pick) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      have earlier := ih (by omega)
      obtain ⟨values, after⟩ := shape n (by omega)
      rw [if_neg (by omega : n ≠ 18)] at after
      refine earlier.append (fragment_path (earlier.keeps_placed placement) (after.trans pcPick) code (select_grants _ ?_ ?_ ?_))
      · rw [values.original,src]
        exact earlier.keeps_grant _ (pointPerm _ ((atTail.windows .mul).source (8*n) (by omega) (by change 8*n+8 ≤ 144; omega)))
      · rw [values.computed,tmp]
        apply earlier.keeps_grant
        apply pointPerm
        change (Access.read ((layout c.cpu).work+336#64+BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
        rw [show 336#64 = BitVec.ofNat 64 336 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (atTail.windows .mul).workRead (336+8*n) (by omega) (by change 336+8*n+8 ≤ 480; omega)
      · rw [values.destination,dst]
        exact earlier.keeps_grant _ (pointPerm _ (incoming _ (c.writeOutput (8*n) (by omega) (by change 8*n+8 ≤ 144; omega))))
  have last := selectPath 18 (by decide)
  obtain ⟨val,pc⟩ := shape 18 (by decide)
  have mem := val.memory
  rw [pickMem,src,dst,tmp,reduced] at mem
  have zero : (((readWords s.mem ((layout c.cpu).source+96#64)).orReduce) == 0#64) =
      (inputValue (layout c.cpu) s.mem 2 == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact zero_reduce _
  rw [zero] at mem
  rw [if_pos rfl,pcPick,BitVec.add_assoc] at pc
  exact ⟨mem,(selection_stack s 18).trans atTail.stack,pc,last.keeps_placed placement,
    ((first.append traceScan).append phase2).append last⟩

end Crypto.BlsG1Double.Standard.RISCV64
