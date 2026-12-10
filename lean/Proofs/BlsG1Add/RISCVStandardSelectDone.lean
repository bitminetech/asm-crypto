import Proofs.BlsG1Add.RISCVStandardSelectorReady
import Proofs.BlsG1Add.RISCVStandardReturn
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance pc_put pc_advance reg_zero)
open Crypto.Poly1305.RISCV64 (Op execute scalar execute_append)
open Crypto.AES128CTR.RISCV64 (observations run_core DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_inside slices_disjoint)

private theorem run_keeps (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) (r : Reg)
    (checked : ∀ op ∈ ops, op.registerTarget ≠ some r) :
    (Crypto.AES128CTR.RISCV64.runDecoded ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    have head := op.keeps_register s r (checked op (by simp))
    exact (ih _ (fun j h => checked j (List.mem_cons_of_mem _ h))).trans head

private theorem advance_abi (s : CPU) :
    (execute advance s).reg 1#5 = s.reg 1#5 ∧ (execute advance s).reg 2#5 = s.reg 2#5 := by
  have safeImage : (aesOps advance).all (fun op => decide (op.registerTarget ≠ some 1#5 ∧ op.registerTarget ≠ some 2#5)) =
      true := by decide +kernel
  have safe (op : Crypto.AES128CTR.RISCV64.Op) (known : op ∈ aesOps advance) :
      op.registerTarget ≠ some 1#5 ∧ op.registerTarget ≠ some 2#5 :=
    of_decide_eq_true (List.all_eq_true.mp safeImage op known)
  have walk : Crypto.AES128CTR.RISCV64.runDecoded (aesOps advance) s = execute advance s := run_core _ _
  rw [← walk]
  exact ⟨run_keeps _ _ _ (fun i h => (safe i h).1),run_keeps _ _ _ (fun i h => (safe i h).2)⟩

theorem loop_abi (s : CPU) (n : Nat) :
    (selectLoop s n).reg 1#5 = s.reg 1#5 ∧ (selectLoop s n).reg 2#5 = s.reg 2#5 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let t := selectLoop s k
    let wrote := execute selectionWord t
    have known := word_effect t
    have kept := advance_abi wrote
    change (execute iterationCode t).reg 1#5 = _ ∧ (execute iterationCode t).reg 2#5 = _
    rw [iterationCode,execute_append]
    exact ⟨kept.1.trans ((known.registers _ (by decide) (by decide) (by decide)).trans ih.1),
      kept.2.trans ((known.registers _ (by decide) (by decide) (by decide)).trans ih.2)⟩

def selectorReturn : List Op := [scalar (.addi 10 0 0#64) 2,scalar .ret 2]
def selectorOut (s : CPU) := execute selectorReturn (selectLoop (readyLoop s) 18)

theorem execute_ret (s : CPU) :
    execute selectorReturn s = {(s.put 10#5 0#64) with pc := s.reg 1#5 &&& ~~~1#64} := by
  simp [selectorReturn,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    reg_put,reg_advance,pc_put,pc_advance]
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  rw [zero]
  rfl

theorem selector_ret_path {initial s : CPU} (placed : Placed initial s)
    (pc : s.pc = Image.selector.addr initial+294#64) :
    Path initial s (observations (aesOps selectorReturn) s) (execute selectorReturn s) := by
  have checked : checkFragment riscvSelectInstructions 294 (aesOps selectorReturn) = true := by decide +kernel
  have path := Path.one placed Image.selector checked pc (DataGrants.no_memory _ _ rfl)
  have ran : Crypto.AES128CTR.RISCV64.runDecoded (aesOps selectorReturn) s = execute selectorReturn s := run_core _ _
  rw [ran] at path
  exact path

structure SelectorResult {base : Addr} (c : Invocation base) (s t : CPU) : Prop where
  memory : t.mem = selectionMemory (readyLoop s)
    (choice (Probe.firstZero.answer s) (Probe.secondZero.answer s) (Probe.sameU.answer s) (Probe.sameS.answer s)) 18
  stack : t.reg 2#5 = (layout c.cpu).work
  pc : t.pc = c.cpu.pc+390#64
  output : t.reg 19#5 = (layout c.cpu).destination
  status : t.reg 10#5 = 0#64
  frame : ∀ p, ¬(pointRegion ((layout c.cpu).work+576#64)).Contains p →
    ¬(pointRegion (layout c.cpu).work).Contains p → t.mem.cells p = s.mem.cells p

def selectTrace (s : CPU) :=
  prepTrace s ++ loopTrace (readyLoop s) 18 ++ observations (aesOps selectorReturn) (selectLoop (readyLoop s) 18)

attribute [local irreducible] execute readyLoop selectLoop

theorem selector {base : Addr} (c : Invocation base) {s : CPU} (front : Front c s) :
    Path c.cpu s (selectTrace s) (selectorOut s) ∧ Ready c s (readyLoop s) ∧
      SelectorResult c s (selectorOut s) := by
  obtain ⟨prep,ready⟩ := prepare_selector c front
  let t := readyLoop s
  let out := selectLoop t 18
  have loop := loop_path (prep.keeps_placed front.ready.placed) ready.pc ready.rights ready.counter ready.mask 18 (by decide)
  have a := prep.append loop
  have known := selection_loop t ready.rights ready.counter ready.mask 18 (by decide)
  have abi := loop_abi t 18
  have stop : out.pc = Image.selector.addr c.cpu+294#64 := by
    rw [show out.pc = _ from known.pc,if_pos rfl,ready.pc,BitVec.add_assoc]; rfl
  have path := selector_ret_path (a.keeps_placed front.ready.placed) stop
  have mem : (selectorOut s).mem = out.mem := by
    have same := congrArg CPU.mem (execute_ret out)
    exact same
  have sp : (selectorOut s).reg 2#5 = (layout c.cpu).work := by
    have x := congrArg (fun q : CPU => q.reg 2#5) (execute_ret out)
    change (selectorOut s).reg 2#5 = (out.put 10#5 0#64).reg 2#5 at x
    rw [x,reg_put]
    exact abi.2.trans ready.stack
  have pc : (selectorOut s).pc = c.cpu.pc+390#64 := by
    have x := congrArg CPU.pc (execute_ret out)
    change (selectorOut s).pc = out.reg 1#5 &&& ~~~1#64 at x
    rw [x,abi.1,ready.link]
    apply Crypto.HMACSHA256.RISCV64.aligned_link
    rw [BitVec.toNat_add]
    have h := c.placed.even .wrapper
    change c.cpu.pc.toNat % 2 = 0 at h
    change (c.cpu.pc.toNat+390)%2^64%2=0
    omega
  have keepLoop (u : CPU) (n : Nat) : (selectLoop u n).reg 19#5 = u.reg 19#5 := by
    induction n with
    | zero => simp only [selectLoop]
    | succ n ih =>
      have safe : (aesOps iterationCode).all (fun op => decide (op.registerTarget ≠ some 19#5)) = true := by
        decide +kernel
      have hold (op : Crypto.AES128CTR.RISCV64.Op) (hit : op ∈ aesOps iterationCode) :
          op.registerTarget ≠ some 19#5 := of_decide_eq_true (List.all_eq_true.mp safe op hit)
      rw [selectLoop,← run_core]
      exact (run_keeps _ _ _ hold).trans ih
  have keepReady : t.reg 19#5 = s.reg 19#5 := by
    unfold t readyLoop
    have starts := setup_fill (scanned s)
    have first := (probe_effect .sameS s).stable 19#5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    have middle := (probe_effect .sameU (probeResult .sameS s)).stable 19#5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have last := (probe_effect .secondZero (probeResult .sameU (probeResult .sameS s))).stable 19#5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have final := (probe_effect .firstZero (probeResult .secondZero (probeResult .sameU (probeResult .sameS s)))).stable
      19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have keepCode : ∀ op ∈ aesOps fillCode, op.registerTarget ≠ some 19#5 := by
      intro op hit
      exact of_decide_eq_true (List.all_eq_true.mp (show (aesOps fillCode).all
        (fun op => decide (op.registerTarget ≠ some 19#5)) = true from by decide +kernel) _ hit)
    have loop (n : Nat) : (fillLoop (fillStart s) n).reg 19#5 = (fillStart s).reg 19#5 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        change (execute fillCode (fillLoop (fillStart s) n)).reg 19#5 = _
        rw [← run_core]
        exact (run_keeps _ _ _ keepCode).trans ih
    exact ((setup_loop (filled s)).stable 19#5 (by decide) (by decide)).trans
      ((loop 6).trans ((starts.stable 19#5 (by decide) (by decide) (by decide)).trans
        (final.trans (last.trans (middle.trans first)))))
  have output : (selectorOut s).reg 19#5 = (layout c.cpu).destination := by
    unfold selectorOut
    rw [execute_ret]
    change (out.put 10#5 0#64).reg 19#5 = _
    simp only [reg_put,if_false,if_true,show (19#5 : Reg) ≠ 10#5 by decide,
      show (19#5 : Reg) ≠ 0#5 by decide]
    exact (keepLoop t 18).trans (keepReady.trans front.ready.output)
  have status : (selectorOut s).reg 10#5 = 0#64 := by
    unfold selectorOut
    rw [execute_ret]
    change (out.put 10#5 0#64).reg 10#5 = _
    simp [reg_put]
  refine ⟨a.append path,ready,⟨mem.trans known.memory,sp,pc,output,status,?_⟩⟩
  intro p result work
  rw [mem,known.memory,selectionMemory,show t.reg 12#5 = _ from ready.output]
  exact (writeWords_outside _ _ _ _ p (caller_outside_delta _ (work_extent c 576 (by decide)) p result)).trans
    (ready.frame p work)

end Crypto.BlsG1Add.Standard.RISCV64
