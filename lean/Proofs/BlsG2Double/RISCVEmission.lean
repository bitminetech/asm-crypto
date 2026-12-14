import Proofs.BlsG2Double.RISCVLoopPath
import Proofs.BlsG2Double.ZeroWords

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.BlsG1Double (selectMemory)
open Crypto.BlsG1Double.RISCV64 (mask makeMask make_mask)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_zero reg_advance pc_advance pc_put)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFp12Conjugate (slice slice_valid)
open Crypto.AES128CTR.RISCV64 (DataGrants observations FixedOperands run_core)

def scanStart (s : CPU) := execute testArgs s
def scanned (s : CPU) := loop testCycle 12 (scanStart s)
def selectionStart (s : CPU) := execute selectArgs (scanned s)
def emitted (s : CPU) := loop selectCycle 36 (selectionStart s)

structure ScanStart (s t : CPU) : Prop where
  memory : t.mem = s.mem
  cursor : t.reg 29#5 = s.reg 18#5+192#64
  count : t.reg 7#5 = 12#64
  acc : t.reg 5#5 = 0#64
  pc : t.pc = s.pc+8#64

theorem scan_setup (s : CPU) : ScanStart s (scanStart s) := by
  constructor <;>
    simp [scanStart, testArgs, execute, scalar_addi,
      reg_put, reg_advance, reg_zero, pc_advance, pc_put, BitVec.add_assoc]

structure SelectorSetup (s t : CPU) : Prop where
  mem : t.mem = s.mem
  source : t.reg 29#5 = s.reg 18#5
  destination : t.reg 30#5 = s.reg 9#5
  output : t.reg 31#5 = s.reg 2#5+96#64
  count : t.reg 7#5 = 36#64
  acc : t.reg 5#5 = mask (s.reg 5#5)
  pc : t.pc = s.pc+20#64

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
    scalar (.addi 31 2 96#64) 4, scalar (.addi 7 0 36#64) 4]
  have split : selectArgs = makeMask ++ rest := rfl
  rw [split,Crypto.Poly1305.RISCV64.execute_append]
  let t := execute makeMask s
  have bit : t.reg 5#5 = mask (s.reg 5#5) := make_mask s
  have unchanged (r : Reg) (within : r ∈ ([2#5,9#5,18#5] : List Reg)) :
      t.reg r = s.reg r := phase_regs s (by decide +kernel) r within
  have headPC : t.pc = s.pc+8#64 := by
    change s.pc + 4#64 + 4#64 = s.pc + 8#64
    rw [BitVec.add_assoc]
    rfl
  have headMem : t.mem = s.mem := rfl
  change SelectorSetup s (execute rest t)
  constructor <;>
    simp [rest, execute, scalar_add, scalar_addi,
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
  | zero => exact (phase_regs (scanned s) (by decide +kernel) 2#5 (by decide)).trans (scan_regs s 12 2#5 (by decide))
  | succ n ih =>
    exact (phase_regs (loop selectCycle n (selectionStart s)) (by decide +kernel) 2#5 (by decide)).trans ih

private abbrev checksSaved (ops : List Op) : Prop :=
  ∀ i : Fin 13, unspilled i → (aesOps ops).all
    (fun op => decide (op.registerTarget ≠ some (savedReg i))) = true

private theorem phase_retains {ops : List Op} (s : CPU) (checked : checksSaved ops)
    (i : Fin 13) (kept : unspilled i) : (execute ops s).reg (savedReg i) = s.reg (savedReg i) := by
  rw [← run_core ops s]
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op member
  exact of_decide_eq_true (List.all_eq_true.mp (checked i kept) op member)

private theorem loop_retains {ops : List Op} (s : CPU) (checked : checksSaved ops)
    (i : Fin 13) (kept : unspilled i) (n : Nat) : (loop ops n s).reg (savedReg i) = s.reg (savedReg i) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (phase_retains (loop ops n s) checked i kept).trans ih

theorem emitted_retains (s : CPU) (i : Fin 13) (kept : unspilled i) :
    (emitted s).reg (savedReg i) = s.reg (savedReg i) :=
  (loop_retains (ops := selectCycle) (selectionStart s) (by decide +kernel) i kept 36).trans
    ((phase_retains (ops := selectArgs) (scanned s) (by decide +kernel) i kept).trans
      ((loop_retains (ops := testCycle) (scanStart s) (by decide +kernel) i kept 12).trans
        (phase_retains (ops := testArgs) s (by decide +kernel) i kept)))

private theorem computed_region {base : Addr} (c : Invocation base) :
    pointRegion (computedBase (layout c.cpu)) = slice (workRegion (layout c.cpu)) 96 288 := rfl

structure Emission {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  memory : (emitted s).mem = selectMemory s.mem (layout c.cpu).destination (layout c.cpu).source
    (computedBase (layout c.cpu)) (zeroPair (inputValue (layout c.cpu) s.mem 2)) 36
  sp : (emitted s).reg 2#5 = (layout c.cpu).work
  pc : (emitted s).pc = c.cpu.pc+300#64
  placed : Placed c.cpu (emitted s)
  path : Path c.cpu s
    (observations (aesOps testArgs) s ++ loopEvents testCycle (scanStart s) 12 ++
    observations (aesOps selectArgs) (scanned s) ++ loopEvents selectCycle (selectionStart s) 36) (emitted s)

theorem emission {base : Addr} (c : Invocation base) {s : CPU}
    (atTail : AtWrapper c.cpu s 220) (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    Emission c s := by
  let scan := scanStart s
  let test := scanned s
  let pick := selectionStart s
  have args := scan_setup s
  have pcScan : scan.pc = c.cpu.pc+228#64 := by
    rw [show scan.pc = s.pc+8#64 from args.pc,atTail.pc,BitVec.add_assoc]; rfl
  have first := fragment_path atTail.placed atTail.pc wrapper_sites.2.1 (DataGrants.no_memory _ _ rfl)
  have traceScan : Path c.cpu scan (loopEvents testCycle scan 12) test := by
    apply loop_path (first.keeps_placed atTail.placed) wrapper_sites.2.2.1 12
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
      rw [show 192#64 = BitVec.ofNat 64 192 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact atTail.windows.source (192+8*n) (by omega) (by change 192+8*n+8 ≤ 288; omega)
  have testMemory : test.mem = s.mem := (scan_loop scan args.count 12 (by decide)).1.memory.trans args.memory
  have testPC : test.pc = c.cpu.pc+244#64 := by
    have loopPC := (scan_loop scan args.count 12 (by decide)).2
    rw [if_pos rfl,pcScan,BitVec.add_assoc] at loopPC
    exact loopPC
  let z := readFp2 s.mem ((layout c.cpu).source + 192#64)
  have reduced : test.reg 5#5 = z.c0.orReduce ||| z.c1.orReduce := by
    have outcome := complete_scan scan args.count args.acc
    have source : s.reg 18#5 = (layout c.cpu).source := atTail.source
    rw [args.memory,args.cursor,source] at outcome
    simpa only [z, readFp2, BitVec.add_assoc, BitVec.reduceAdd] using outcome
  have setup := selector_setup test
  have src : pick.reg 29#5 = (layout c.cpu).source :=
    setup.source.trans ((scan_regs s 12 18#5 (by decide)).trans atTail.source)
  have dst : pick.reg 30#5 = (layout c.cpu).destination :=
    setup.destination.trans ((scan_regs s 12 9#5 (by decide)).trans atTail.output)
  have tmp : pick.reg 31#5 = computedBase (layout c.cpu) := by
    have sp : test.reg 2#5 = (layout c.cpu).work := (scan_regs s 12 2#5 (by decide)).trans atTail.stack
    rw [show pick.reg 31#5 = test.reg 2#5+96#64 from setup.output,sp]
    rfl
  have setupGrants : DataGrants (aesOps selectArgs) test := ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have phase2 := fragment_path (traceScan.keeps_placed (first.keeps_placed atTail.placed))
    testPC wrapper_sites.2.2.2.1 setupGrants
  have pcPick : pick.pc = c.cpu.pc+264#64 := by
    rw [show pick.pc = test.pc+20#64 from setup.pc,testPC,BitVec.add_assoc]; rfl
  have code := wrapper_sites.2.2.2.2.1
  have valid := layout_valid c
  have good : (pointRegion (computedBase (layout c.cpu))).Valid := by
    rw [computed_region c]
    exact slice_valid _ 96 288 valid.work (by change 384 ≤ 480; decide) (by decide)
  have apart : (pointRegion (layout c.cpu).destination).Disjoint (pointRegion (computedBase (layout c.cpu))) := by
    intro p both
    apply c.stackOutput p ⟨?_, both.1⟩
    have inside : (workRegion (layout c.cpu)).Contains p := by
      rw [computed_region c] at both
      exact Crypto.BlsFp12Conjugate.slice_inside _ 96 288 valid.work
        (by change 384 ≤ 480; decide) (by decide) _ both.2
    rw [work_slice] at inside
    exact Crypto.BlsFp12Conjugate.slice_inside _ 384 480 c.stackValid
      (by change 864 ≤ 896; decide) (by decide) _ inside
  have shape (n : Nat) (fits : n ≤ 36) := select_loop pick setup.count (test.reg 5#5) setup.acc
    (by rw [dst]; exact c.outputValid) (by rw [src]; exact c.sourceValid) (by rw [tmp]; exact good)
    (by rw [src,dst]; exact .inr c.aliases) (by rw [tmp,dst]; exact apart) n fits
  have pickMem : pick.mem = s.mem := setup.mem.trans testMemory
  let pointPerm := fun a (allowed : a.permitted s.mem = true) =>
    phase2.keeps_grant a (traceScan.keeps_grant a (first.keeps_grant a allowed))
  have placement := phase2.keeps_placed (traceScan.keeps_placed (first.keeps_placed atTail.placed))
  have selectPath (n : Nat) (fits : n ≤ 36) : Path c.cpu pick (loopEvents selectCycle pick n) (loop selectCycle n pick) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      have earlier := ih (by omega)
      obtain ⟨values, after⟩ := shape n (by omega)
      rw [if_neg (by omega : n ≠ 36)] at after
      refine earlier.append (fragment_path (earlier.keeps_placed placement) (after.trans pcPick) code (select_grants _ ?_ ?_ ?_))
      · rw [values.original,src]
        exact earlier.keeps_grant _ (pointPerm _ (atTail.windows.source (8*n) (by omega) (by change 8*n+8 ≤ 288; omega)))
      · rw [values.computed,tmp]
        apply earlier.keeps_grant
        apply pointPerm
        change (Access.read ((layout c.cpu).work+96#64+BitVec.ofNat 64 (8*n)) .double).permitted s.mem = true
        rw [show 96#64 = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact atTail.windows.workRead (96+8*n) (by omega) (by change 96+8*n+8 ≤ 480; omega)
      · rw [values.destination,dst]
        exact earlier.keeps_grant _ (pointPerm _ (incoming _ (c.writeOutput (8*n) (by omega) (by change 8*n+8 ≤ 288; omega))))
  have last := selectPath 36 (by decide)
  obtain ⟨val,pc⟩ := shape 36 (by decide)
  have mem := val.memory
  rw [pickMem,src,dst,tmp,reduced] at mem
  have zero : ((z.c0.orReduce ||| z.c1.orReduce) == 0#64) =
      zeroPair (inputValue (layout c.cpu) s.mem 2) := by
    change _ = zeroPair z.values
    exact zero_components z.c0 z.c1
  rw [zero] at mem
  rw [if_pos rfl,pcPick,BitVec.add_assoc] at pc
  exact ⟨mem,(selection_stack s 36).trans atTail.stack,pc,last.keeps_placed placement,
    ((first.append traceScan).append phase2).append last⟩

end Crypto.BlsG2Double.RISCV64
