import Proofs.BlsG2Add.RISCVComparePath
import Proofs.BlsG2Add.RISCVStart

set_option autoImplicit false
set_option maxRecDepth 16500
set_option maxHeartbeats 5100000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants run_core run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def assembledComparison (s : CPU) (left right : Addr) (dst : Reg) :=
  runDecoded (masked dst) (compareOutput s left right)

def compareEvents (s : CPU) (left right : Addr) (dst : Reg) :=
  (observations (aesOps (compareSetup left right)) s ++ loopEvents compareCycle (compareInit s left right) 12) ++
    observations (masked dst) (compareOutput s left right)

structure ComparisonSites (start : Nat) (left right : Addr) (dst : Reg) : Prop where
  setup : checkFragment riscvInstructions start (aesOps (compareSetup left right)) = true
  cycle : checkFragment riscvInstructions (start+12) (aesOps compareCycle) = true
  mask : checkFragment riscvInstructions (start+38) (masked dst) = true

theorem adjust_pointer {base : Addr} (c : Invocation base) {s out : CPU} {offs : Nat} {events : List (List Access)}
    (ready : AtWrapper c.cpu s offs) (path : Path c.cpu s events out) (next : Nat)
    (wherePC : out.pc = c.cpu.pc+BitVec.ofNat 64 next)
    (first : out.reg 9#5 = s.reg 9#5) (second : out.reg 18#5 = s.reg 18#5)
    (destination : out.reg 19#5 = s.reg 19#5) (stack : out.reg 2#5 = s.reg 2#5) :
    AtWrapper c.cpu out next :=
  ⟨wherePC,first.trans ready.first,second.trans ready.second,destination.trans ready.output,stack.trans ready.stack,
    path.keeps_placed ready.placed,ready.windows.transport (fun a h => path.keeps_grant a h),
    (path.frame ready.scope).1,pool_kept c path ready.scope ready.pool,fun a h => path.keeps_grant a (ready.grants a h)⟩

theorem compare_native {base : Addr} (c : Invocation base) {s : CPU} {start : Nat} {left right : Addr} {dst : Reg}
    (ready : AtWrapper c.cpu s start) (checked : ComparisonSites start left right dst)
    (argL : Fin 11) (argR : Fin 11)
    (leftOff : left = BitVec.ofNat 64 (96 * argL.val)) (rightOff : right = BitVec.ofNat 64 (96 * argR.val))
    (existsReg : dst ≠ 0#5) :
    let out := assembledComparison s left right dst
    Path c.cpu s (compareEvents s left right dst) out ∧
    out.mem = s.mem ∧ out.pc = c.cpu.pc+BitVec.ofNat 64 (start+46) ∧
    out.reg dst = mask (pairEqual (temporaryValue (layout c.cpu) s.mem argL) (temporaryValue (layout c.cpu) s.mem argR)) := by
  let first := compareInit s left right
  let middle := compareOutput s left right
  let out := assembledComparison s left right dst
  have startRun := fragment_path ready.placed ready.pc checked.setup (DataGrants.no_memory _ _ rfl)
  obtain ⟨memory,leftAddr,rightAddr,counter,_,firstPC⟩ := compare_init s left right
  have wherePC : first.pc = c.cpu.pc+BitVec.ofNat 64 (start+12) := by
    change first.pc = _ at firstPC
    rw [firstPC,ready.pc,BitVec.ofNat_add,BitVec.add_assoc]
  have grants (slot : Fin 11) (r : Reg) (atSource : first.reg r = s.reg 2#5+BitVec.ofNat 64 (96 * slot.val))
      (i : Fin 12) : (Access.read (first.reg r + BitVec.ofNat 64 (8 * i.val)) .double).permitted first.mem = true := by
    rw [atSource,show s.reg 2#5 = _ from ready.stack,show first.mem = s.mem from memory]
    exact operand_reads ready.windows (.temporary slot) (8 * i.val) (by omega) (by change _ ≤ 96; have := i.isLt; omega)
  have l : first.reg 29#5 = _ := leftAddr.trans (congrArg (s.reg 2#5 + ·) leftOff)
  have r : first.reg 30#5 = _ := rightAddr.trans (congrArg (s.reg 2#5 + ·) rightOff)
  have stepPath := compare_loop_path c (startRun.keeps_placed ready.placed) wherePC counter checked.cycle
    (grants argL _ l) (grants argR _ r)
  obtain ⟨middleMem,middlePC,numerical⟩ := compare_addresses s left right
  have atMask : middle.pc = c.cpu.pc+BitVec.ofNat 64 (start+38) := by
    change middle.pc = _ at middlePC
    rw [middlePC,ready.pc,BitVec.ofNat_add,BitVec.add_assoc]
  have prefixRun := startRun.append stepPath
  have tail := Path.one (prefixRun.keeps_placed ready.placed) .wrapper checked.mask atMask
    (DataGrants.no_memory _ _ (by cases dst; rfl))
  obtain ⟨mem,maskReg,loc⟩ := masked_value middle dst existsReg
  change _ ∧ out.mem = s.mem ∧ out.pc = _ ∧ out.reg dst = _
  refine ⟨prefixRun.append tail,mem.trans middleMem,?_,?_⟩
  · change out.pc = _ at loc
    rw [loc,middlePC,ready.pc,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · change out.reg dst = _ at maskReg
    rw [maskReg,numerical,leftOff,rightOff,show s.reg 2#5 = _ from ready.stack]
    rfl

theorem comparison_keeps (s : CPU) (left right : Addr) (dst reg : Reg)
    (head : (aesOps (compareSetup left right)).all (fun op => op.registerTarget != some reg) = true)
    (body : (aesOps compareCycle).all (fun op => op.registerTarget != some reg) = true)
    (mask : (masked dst).all (fun op => op.registerTarget != some reg) = true) :
    (assembledComparison s left right dst).reg reg = s.reg reg := by
  have plain (ops : List Op) (t : CPU) (h : ops.all (fun op => op.registerTarget != some reg) = true) :
      (runDecoded ops t).reg reg = t.reg reg := by
    apply run_keeps_register
    exact fun op inList => bne_iff_ne.mp (List.all_eq_true.mp h op inList)
  unfold assembledComparison compareOutput compareInit
  rw [plain _ _ mask,compare_reg _ _ body,← run_core]
  exact plain _ _ head

end Crypto.BlsG2Add.RISCV64
