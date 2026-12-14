import Proofs.BlsG1AddAffine.X86ADXStart
import Proofs.BlsG1Add.X86StandardScanPath
import Proofs.BlsG1Add.X86StandardPredicates

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1AddAffine.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord repeatScan scan_facts scan_reduce scan_path_grants clear_register)
open Crypto.BlsG1Add (equality_reduce zero_reduce)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (byteView)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)

inductive Test where
  | infinity | x | y
  deriving DecidableEq

def Test.compares : Test → Bool
  | .infinity => false
  | _ => true

def Test.offset : Test → Nat
  | .infinity => 0x1a
  | .x => 0x18f
  | .y => 0x209

def Test.branchOffset : Test → Nat
  | .infinity => 0x4d
  | .x => 0x203
  | .y => 0x27d

def Test.mismatch : Test → Nat
  | .infinity => 0x140
  | .x => 0x335
  | .y => 0x28f

def Test.branchWidth : Test → Nat
  | .y => 2
  | _ => 6

def Test.coordinate : Test → Fin 3
  | .infinity => 2
  | .x => 0
  | .y => 1

def Test.slot : Test → Fin 13
  | .y => 2
  | _ => 1

def Test.setup (test : Test) : List Instr :=
  [⟨.lea .q .rcx (fromReg .rbp (BitVec.ofNat 64 (48 * test.coordinate.val))),4⟩] ++
    (if test.compares then
      [⟨.lea .q .rdx (fromReg .rsp (BitVec.ofNat 64 (48 * test.slot.val))),5⟩] else []) ++
    [zeroResult]

def Test.branch (test : Test) := notEqual test.branchOffset test.mismatch test.branchWidth

def Test.body (test : Test) : List Instr :=
  test.setup ++ repeatScan test.compares 6 ++ [testResult, test.branch]

def Test.answer (test : Test) (l : Layout) (m : Mem) : Bool :=
  inputValue l (byteView m) false test.coordinate ==
    if test.compares then temporaryValue l (byteView m) test.slot else 0

theorem Test.exact (test : Test) : checkFragment test.offset test.body = true := by
  cases test <;> decide +kernel

theorem setup_effect (test : Test) (s : Cpu) (live : s.ms = none) :
    let t := execute test.setup s
    t.mem = s.mem ∧
    t.regs.get .rcx = s.regs.get .rbp + BitVec.ofNat 64 (48 * test.coordinate.val) ∧
    (test.compares = true → t.regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 (48 * test.slot.val)) ∧
    t.regs.get .rax = 0 ∧ t.ms = none ∧
    t.rip = s.rip + (if test.compares then 11 else 6) ∧
    ∀ r : GPR, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → t.regs.get r = s.regs.get r := by
  cases test
  all_goals
    simp (config := {decide := true}) [Test.setup, Test.coordinate, Test.slot, Test.compares,
      zeroResult, execute, lea_reg, clear_register, Regs.get_set_same, Regs.get_set_ne,
      Ne.symm, live, BitVec.add_assoc]
  all_goals intro r a b c
  all_goals simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c]

private theorem setup_grants (test : Test) (a : Authority) (s : Cpu) :
    DataGrants a test.setup s := by
  cases test
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  · exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

private theorem local_reads (a : Authority) (r : Crypto.Baseline.Region) (v : r.Valid)
    (grant : CanRead r a) (i : Fin 6) (span : r.bytes = 48) :
    ReadWord a (r.base + BitVec.ofNat 64 (8*i.val)) := by
  intro j width
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant _ (Crypto.ARM64.Imported.caller_region_contains_offset r v _
    (by rw [span]; have := i.isLt; omega))

theorem test_path {base : Val} (c : Invocation base) {s : Cpu} (test : Test)
    (ready : AtWrapper c s test.offset) :
    let out := execute test.body s
    let dest := if test.answer (layout c.cpu) s.mem then test.branchOffset+test.branchWidth else test.mismatch
    ∃ trace, Crypto.X86_64.Linked.LinkedReplay (family base) c.authority s trace out ∧
      AtWrapper c out dest ∧ out.mem = s.mem ∧ trace = wrapperEvents test.body s := by
  dsimp only
  let start := execute test.setup s
  let scanned := execute (repeatScan test.compares 6) start
  let flags := step testResult scanned
  obtain ⟨setupMem, left, right, empty, startLive, startPC, stable⟩ := setup_effect test s ready.ready.live
  have lhs : start.regs.get .rcx = (inputSlot (layout c.cpu) false test.coordinate).base := by
    rw [left,ready.ready.pointers.first]; rfl
  have rhs (h : test.compares = true) : start.regs.get .rdx = (workSlot (layout c.cpu) test.slot).base := by
    rw [right h,ready.ready.pointers.workspace]; rfl
  have reads := scan_path_grants test.compares c.authority start startLive 6 (by decide)
    (fun i => by
      change ReadWord c.authority (start.regs.get .rcx + BitVec.ofNat 64 (8*i.val))
      rw [lhs]
      exact local_reads _ _ (region_operand c (.first test.coordinate)).1
        (region_operand c (.first test.coordinate)).2 i rfl)
    (fun h i => by
      change ReadWord c.authority (start.regs.get .rdx + BitVec.ofNat 64 (8*i.val))
      rw [rhs h]
      exact local_reads _ _ (region_operand c (.temporary test.slot)).1
        (region_operand c (.temporary test.slot)).2 i rfl)
  have scan := scan_facts test.compares start startLive 6
  have zero : (scanned.regs.get .rax == 0) = test.answer (layout c.cpu) s.mem := by
    rw [scan.accumulator,scan_reduce _ _ empty,setupMem,lhs]
    cases test
    · exact zero_reduce _
    · simp only [Test.compares, if_true]
      rw [rhs rfl]
      exact equality_reduce _ _
    · simp only [Test.compares, if_true]
      rw [rhs rfl]
      exact equality_reduce _ _
  have tested : flags = {scanned with
      rip := scanned.rip+3#64
      flags := Flags.logic .q (scanned.regs.get .rax) (scanned.oracle.bits scanned.oracle.cursor) scanned.flags
      oracle := {scanned.oracle with cursor := scanned.oracle.cursor+1}} := by
    unfold flags testResult
    rw [step_test_reg_reg (s := scanned) (len := 3) .q .rax .rax scan.live]
    simp [Cpu.getReg, Value.trunc_q]
  have branchPC : flags.rip = base + BitVec.ofNat 64 test.branchOffset := by
    rw [tested]
    change scanned.rip + 3#64 = _
    rw [scan.pc, startPC, ready.ready.pc]
    cases test <;> simp [Test.compares, Test.offset, Test.branchOffset, BitVec.add_assoc]
  have branchTarget : flags.rip + BitVec.ofNat 64 test.branchWidth +
      BitVec.ofInt 64 ((test.mismatch : Int) - test.branchOffset - test.branchWidth) =
      base + BitVec.ofNat 64 test.mismatch := by
    rw [branchPC]
    cases test <;> simp [Test.mismatch, Test.branchOffset, Test.branchWidth, BitVec.add_assoc]
  have flagsLive : flags.ms = none := by rw [tested]; exact scan.live
  have targetSafe : canonical (base + BitVec.ofNat 64 test.mismatch) = true :=
    ((c.codeRights .wrapper).code _ (by cases test <;> decide +kernel)).1
  have cond : Cc.ne.eval flags.flags = !(test.answer (layout c.cpu) s.mem) := by
    rw [tested, ← zero]
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]
  let destination := if test.answer (layout c.cpu) s.mem then test.branchOffset + test.branchWidth else test.mismatch
  have branch : step test.branch flags = {flags with rip := base + BitVec.ofNat 64 destination} := by
    unfold Test.branch notEqual
    rw [step_jcc _ _ flagsLive (fun _ => by rwa [branchTarget]), cond, branchTarget, branchPC]
    cases answer : test.answer (layout c.cpu) s.mem <;>
      simp [destination, answer, BitVec.ofNat_add, BitVec.add_assoc, Cpu.setRip]
  have full : execute test.body s = step test.branch flags := by
    unfold Test.body
    rw [execute_append, execute_append]
    rfl
  have allData : DataGrants c.authority test.body s := by
    unfold Test.body
    rw [data_grants_append, data_grants_append]
    exact ⟨⟨setup_grants test _ s,reads⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have live : (execute test.body s).ms = none := by rw [full,branch]; exact flagsLive
  obtain ⟨events,walk,_,seen⟩ := wrapper_replay test.exact ready.ready.pc (ready.ready.placed.images .wrapper)
    (c.codeRights .wrapper) allData live
  refine ⟨events,walk,⟨⟨by rw [full, branch], ?_, ready.ready.placed.after walk c.codeRights, live⟩,
    pool_kept c walk ready.pool⟩, ?_, seen⟩
  · rw [full,branch,tested]
    constructor
    · exact (scan.stable .rbp (by decide) (by decide) (by decide) (by decide)).trans
        ((stable .rbp (by decide) (by decide) (by decide)).trans ready.ready.pointers.first)
    · exact (scan.stable .r12 (by decide) (by decide) (by decide) (by decide)).trans
        ((stable .r12 (by decide) (by decide) (by decide)).trans ready.ready.pointers.second)
    · exact (scan.stable .rbx (by decide) (by decide) (by decide) (by decide)).trans
        ((stable .rbx (by decide) (by decide) (by decide)).trans ready.ready.pointers.destination)
    · exact (scan.stable .rsp (by decide) (by decide) (by decide) (by decide)).trans
        ((stable .rsp (by decide) (by decide) (by decide)).trans ready.ready.pointers.workspace)
  · rw [full,branch,tested]
    exact scan.memory.trans setupMem

end Crypto.BlsG1AddAffine.X86_64.ADX
