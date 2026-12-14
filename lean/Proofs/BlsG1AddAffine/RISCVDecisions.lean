import Proofs.BlsG1AddAffine.RISCVStart
import Proofs.BlsG1Add.RISCVStandardScanLoop

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_zero reg_put reg_advance pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations DataGrants DataOperand FixedOperands run_core data_grants_append)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsG1Add.Standard.RISCV64 (scanCode scanLoop ScanFacts scan_facts ScanRights reduced_limbs)
open Crypto.BlsG1Add (equality_reduce zero_reduce)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (Words)

private theorem scan_grants (compare : Bool) (s : CPU)
    (left : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (right : compare = true → (Access.read (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants (aesOps (scanCode compare)) s := by
  cases compare
  · have one : DataGrants (aesOps ([Crypto.Poly1305.RISCV64.scalar (.load .double 6 29 0#64) 4])) s := by
      have seen : (Access.read (s.reg 29#5+0#64) .double).permitted s.mem && true = true := by
        rw [BitVec.add_zero,left]; rfl
      exact ⟨seen,trivial⟩
    exact (data_grants_append _ _ _).mpr ⟨one,DataGrants.no_memory _ _ rfl⟩
  · let reads : List Crypto.Poly1305.RISCV64.Op :=
      [Crypto.Poly1305.RISCV64.scalar (.load .double 6 29 0#64) 4,
       Crypto.Poly1305.RISCV64.scalar (.load .double 28 30 0#64) 4]
    have both : DataGrants (aesOps reads) s := by
      apply DataGrants.of_fixed_operands _ _ [29#5,30#5] (FixedOperands.of_check (by decide +kernel))
      intro op present operand decode
      have address : operand ∈ (aesOps reads).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand :=
        List.mem_filterMap.mpr ⟨op,present,decode⟩
      change operand ∈ [⟨false,29#5,0#64,.double⟩, ⟨false,30#5,0#64,.double⟩] at address
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at address
      rcases address with rfl | rfl
      · simpa only [DataOperand.access,BitVec.add_zero] using left
      · simpa only [DataOperand.access,BitVec.add_zero] using right rfl
    exact (data_grants_append _ _ _).mpr ⟨both,DataGrants.no_memory _ _ rfl⟩

def scanTrace (compare : Bool) (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => scanTrace compare s n ++ observations (aesOps (scanCode compare)) (scanLoop compare s n)

theorem scan_path {initial s : CPU} {off : Nat} (compare : Bool) (placed : Placed initial s)
    (pc : s.pc = Image.wrapper.addr initial + BitVec.ofNat 64 off)
    (code : checkFragment riscvInstructions off (aesOps (scanCode compare)) = true)
    (counter : s.reg 7#5 = 6#64) (rights : ScanRights compare s) (n : Nat) (bound : n ≤ 6) :
    Path initial s (scanTrace compare s n) (scanLoop compare s n) := by
  induction n with
  | zero => exact .nil _
  | succ k ih =>
    let t := scanLoop compare s k
    have head := ih (by omega)
    have known : ScanFacts compare s t k := scan_facts compare s counter k (by omega)
    have left : (Access.read (t.reg 29#5) .double).permitted t.mem = true := by
      rw [known.left,known.memory]
      exact rights.left ⟨k,by omega⟩
    have right (h : compare = true) : (Access.read (t.reg 30#5) .double).permitted t.mem = true := by
      rw [known.right,if_pos (show compare = true from h),known.memory]
      exact rights.right h ⟨k,by omega⟩
    have pos : t.pc = Image.wrapper.addr initial + BitVec.ofNat 64 off := by
      rw [known.pc,if_neg (by omega : k ≠ 6),pc]
    have next := Path.one (head.keeps_placed placed) Image.wrapper code pos (scan_grants compare t left right)
    have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps (scanCode compare)) (scanLoop compare s k) =
        execute (scanCode compare) (scanLoop compare s k) := run_core _ _
    rw [ran] at next
    exact head.append next


inductive Test where
  | infinity | x | y
  deriving DecidableEq

def Test.compares : Test → Bool
  | .infinity => false
  | _ => true

def Test.setup : Test → List Op
  | .infinity => BlsG1Double.RISCV64.testArgs
  | .x => compareArgs 0 48
  | .y => compareArgs 1 96

def Test.offset : Test → Nat
  | .infinity => 0x3e
  | .x => 0xc8
  | .y => 0xf0

def Test.scanOffset : Test → Nat
  | .infinity => 0x46
  | .x => 0xd2
  | .y => 0xfc

def Test.branchOffset : Test → Nat
  | .infinity => 0x56
  | .x => 0xec
  | .y => 0x116

def Test.mismatched : Test → Nat
  | .infinity => 0x98
  | .x => 0x17e
  | .y => 0x124

def Test.coordinate : Test → Fin 3
  | .infinity => 2
  | .x => 0
  | .y => 1

def Test.slot : Test → Fin 13
  | .y => 2
  | _ => 1

def Test.answer (test : Test) (l : Layout) (m : Arm64.Memory) : Bool :=
  inputValue l m false test.coordinate == (if test.compares then temporaryValue l m test.slot else 0)

def Test.branch (test : Test) : Op := nonzero 5 test.branchOffset test.mismatched

def Test.after (test : Test) (s : CPU) : CPU :=
  test.branch.step (scanLoop test.compares (execute test.setup s) 6)

def Test.trace (test : Test) (s : CPU) : List (List Access) :=
  let start := execute test.setup s
  (observations (aesOps test.setup) s ++ scanTrace test.compares start 6) ++
    observations (aesOps [test.branch]) (scanLoop test.compares start 6)

private theorem setup_code (test : Test) :
    checkFragment riscvInstructions test.offset (aesOps test.setup) = true := by cases test <;> decide +kernel

private theorem scan_checked (test : Test) :
    checkFragment riscvInstructions test.scanOffset (aesOps (scanCode test.compares)) = true := by
  cases test <;> decide +kernel

private theorem checked_branch (test : Test) :
    checkFragment riscvInstructions test.branchOffset (aesOps [test.branch]) = true := by
  cases test <;> decide +kernel

private theorem setup_grants (test : Test) (s : CPU) :
    DataGrants (aesOps test.setup) s :=
  DataGrants.no_memory _ _ (by cases test <;> rfl)

private theorem branch_grants (test : Test) (s : CPU) :
    DataGrants (aesOps [test.branch]) s :=
  DataGrants.no_memory _ _ (by cases test <;> rfl)

private theorem branch_effect (test : Test) (s : CPU) :
    let t := test.branch.step s
    t.mem = s.mem ∧ (∀ r, t.reg r = s.reg r) ∧
      t.pc = if s.reg 5 = 0 then s.pc+4 else s.pc + BitVec.ofInt 64 ((test.mismatched : Int) - test.branchOffset) := by
  by_cases zero : s.reg 5#5 = 0#64 <;>
    simp [Test.branch, nonzero, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.Branch.taken, show s.reg 0#5 = 0#64 from reg_zero s, zero, pc_advance, reg_advance]
  all_goals exact fun _ => rfl

private theorem setup_effect (test : Test) (s : CPU) :
    let mid := execute test.setup s
    mid.reg 29#5 = s.reg 18 + BitVec.ofNat 64 (48 * test.coordinate.val) ∧
    (test.compares = true → mid.reg 30#5 = s.reg 2 + BitVec.ofNat 64 (48 * test.slot.val)) ∧
    mid.reg 7 = 6 ∧ mid.reg 5 = 0 ∧ mid.mem = s.mem ∧
    mid.reg 9 = s.reg 9 ∧ mid.reg 18 = s.reg 18 ∧ mid.reg 19 = s.reg 19 ∧ mid.reg 2 = s.reg 2 ∧
    mid.pc = s.pc + BitVec.ofNat 64 (test.scanOffset - test.offset) := by
  cases test <;>
    simp [Test.setup, Test.coordinate, Test.slot, Test.compares, Test.scanOffset, Test.offset, compareArgs,
      inputAddress, BlsG1Double.RISCV64.testArgs, BlsG1Double.RISCV64.scalar, scalar, execute,
      Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      reg_put, show s.reg 0#5 = 0#64 from reg_zero s, reg_advance, pc_advance, BitVec.add_assoc]

theorem test_path {base : Addr} (c : Invocation base) {s : CPU} (test : Test)
    (ready : AtWrapper c.cpu s test.offset) :
    let out := test.after s
    let destination := if test.answer (layout c.cpu) s.mem then test.branchOffset + 4 else test.mismatched
    ∃ events, Path c.cpu s events out ∧ AtWrapper c.cpu out destination ∧ out.mem = s.mem ∧ events = test.trace s := by
  dsimp only
  let setup := execute test.setup s
  let body := scanLoop test.compares setup 6
  obtain ⟨left,right,count,empty,setupMem,outReg,firstReg,secondReg,stackReg,setupPC⟩ := setup_effect test s
  have leftBase : setup.reg 29#5 = (inputSlot (layout c.cpu) false test.coordinate).base := by
    rw [left, ready.first]
    rfl
  have rightBase (h : test.compares = true) :
      setup.reg 30#5 = (workSlot (layout c.cpu) test.slot).base := by
    rw [right h, ready.stack]
    rfl
  have rights : ScanRights test.compares setup := by
    refine ⟨fun (i : Fin 6) => ?_, fun h (i : Fin 6) => ?_⟩
    · change (Access.read (setup.reg 29#5 + BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted setup.mem = true
      rw [setupMem,leftBase]
      exact operand_reads (ready.windows .mul) (.first test.coordinate) (8 * Fin.val i) (by omega)
        (by change _ ≤ 48; have := i.isLt; omega)
    · change (Access.read (setup.reg 30#5 + BitVec.ofNat 64 (8 * Fin.val i)) .double).permitted setup.mem = true
      rw [setupMem,rightBase h]
      exact operand_reads (ready.windows .mul) (.temporary test.slot) (8 * Fin.val i) (by omega)
        (by change _ ≤ 48; have := i.isLt; omega)
  have start := Path.one ready.placed .wrapper (setup_code test) ready.pc (setup_grants test s)
  rw [show Crypto.AES128CTR.RISCV64.runDecoded (aesOps test.setup) s = setup from run_core _ _] at start
  have firstSite : setup.pc = c.cpu.pc + BitVec.ofNat 64 test.scanOffset := by
    rw [setupPC, ready.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases test <;> rfl
  have scans := scan_path test.compares (start.keeps_placed ready.placed)
    firstSite (scan_checked test) count rights 6 (by decide)
  have scan := scan_facts test.compares setup count 6 (by decide)
  have scanPC : body.pc = c.cpu.pc + BitVec.ofNat 64 test.branchOffset := by
    rw [scan.pc, firstSite]
    cases test <;> simp [Test.compares, Test.scanOffset, Test.branchOffset, BitVec.add_assoc]
  have answer : (body.reg 5#5 == 0#64) = test.answer (layout c.cpu) s.mem := by
    change ((scanLoop test.compares setup 6).reg 5#5 == 0#64) = _
    rw [scan.result, reduced_limbs _ _ empty, setupMem, leftBase]
    cases test
    · exact zero_reduce _
    · simp only [Test.compares, if_true]
      rw [rightBase rfl]
      exact equality_reduce _ _
    · simp only [Test.compares, if_true]
      rw [rightBase rfl]
      exact equality_reduce _ _
  have stop := Path.one ((start.append scans).keeps_placed ready.placed) .wrapper
    (checked_branch test) scanPC (branch_grants test body)
  have executed : Crypto.AES128CTR.RISCV64.runDecoded (aesOps [test.branch]) body = test.after s := by
    exact (run_core _ _).trans rfl
  rw [executed] at stop
  obtain ⟨mem,keep,pc⟩ := branch_effect test body
  have stateMem : (test.after s).mem = s.mem := (mem.trans scan.memory).trans setupMem
  have statePC : (test.after s).pc = c.cpu.pc + BitVec.ofNat 64
      (if test.answer (layout c.cpu) s.mem then test.branchOffset + 4 else test.mismatched) := by
    change (test.branch.step body).pc = _
    rw [pc, scanPC]
    by_cases equal : body.reg 5#5 = 0#64
    · have outcome : test.answer (layout c.cpu) s.mem = true := answer.symm.trans (beq_iff_eq.mpr equal)
      change (if body.reg 5#5 = 0#64 then _ else _) = _
      rw [if_pos equal, outcome]
      cases test <;> simp [Test.branchOffset, BitVec.add_assoc]
    · have outcome : test.answer (layout c.cpu) s.mem = false := answer.symm.trans (beq_eq_false_iff_ne.mpr equal)
      change (if body.reg 5#5 = 0#64 then _ else _) = _
      rw [if_neg equal, outcome]
      cases test <;> simp [Test.branchOffset, Test.mismatched, BitVec.add_assoc]
  have allPaths := (start.append scans).append stop
  refine ⟨_, allPaths, ⟨statePC, ?_, ?_, ?_, ?_, allPaths.keeps_placed ready.placed, ?_, ?_, ?_⟩, stateMem,rfl⟩
  · exact (keep 18).trans ((scan.preserved 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (firstReg.trans ready.first))
  · exact (keep 19).trans ((scan.preserved 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (secondReg.trans ready.second))
  · exact (keep 9).trans ((scan.preserved 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (outReg.trans ready.output))
  · exact (keep 2).trans ((scan.preserved 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (stackReg.trans ready.stack))
  · rw [stateMem]; exact ready.windows
  · rw [stateMem]; exact ready.scope
  · exact pools_kept c allPaths ready.scope ready.pool

end Crypto.BlsG1AddAffine.RISCV64
