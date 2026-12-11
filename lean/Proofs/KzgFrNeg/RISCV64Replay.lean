import Proofs.KzgFrNeg.RISCV64Arithmetic
import Proofs.Poly1305.RISCV64LeafPath
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.KzgFrNeg.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute LeafImage LeafGrants SameLeafAddresses Replay loaded
  checkLeafPath leaf_fragment leaf_fragment_public)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def leaf : LeafImage := ⟨riscvInstructions, 10#5, 11#5, 32, 32, .double⟩
def locator : LeafImage := ⟨riscvInstructions, 0#5, 11#5, 0, 32, .byte⟩

def pooled : LeafImage := ⟨riscvInstructions, 16#5, 11#5, 32, 32, .double⟩

def front : List Op := loads ++ testZero
def tailCode : List Op := body ++ [clearStatus, scalar .ret 2]

theorem phases : program = (front ++ locate) ++ tailCode := by
  simp [program, front, tailCode, List.append_assoc]

theorem prepare_shape : prepare = front ++ locate := rfl

set_option maxRecDepth 8192 in
theorem first_checked : checkLeafPath leaf 0 front = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem locator_checked : checkLeafPath locator 28 locate = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem tail_checked : checkLeafPath pooled 38 tailCode = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem front_frame (s : CPU) :
    let out := execute front s
    out.pc = s.pc + 28 ∧ out.reg 11#5 = s.reg 11#5 ∧ out.reg 1#5 = s.reg 1#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [front, loads, testZero, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem prepare_stack (s : CPU) : (execute prepare s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [prepare, loads, testZero, locate, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step]

attribute [local irreducible] execute

structure Path (base : Addr) (s : CPU) (a b c : List (List Access)) : Prop where
  first : Replay riscvInstructions base s front a (execute front s)
  locatePool : Replay riscvInstructions base (execute front s) locate b (execute prepare s)
  finish : Replay riscvInstructions base (execute prepare s) tailCode c (execute program s)

theorem Path.full {base : Addr} {s : CPU} {a b c : List (List Access)} (run : Path base s a b c) :
    Replay riscvInstructions base s program ((a ++ b) ++ c) (execute program s) := by
  rw [phases]
  exact (run.first.append run.locatePool).append run.finish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem path {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded riscvInstructions base s)
    (grants : LeafGrants leaf base s)
    (poolRead : s.mem.canRead (base + BitVec.ofNat 64 riscvModulusOffset) 32 = true)
    (poolAligned : (base + BitVec.ofNat 64 riscvModulusOffset).toNat % 8 = 0) :
    ∃ a b c, Path base s a b c := by
  obtain ⟨a, entry⟩ := leaf_fragment leaf first_checked (by simpa using pc) code grants
  obtain ⟨pc₁, dst₁, _, _, mem₁⟩ := front_frame s
  have locatorGrants : LeafGrants locator base (execute front s) := by
    refine ⟨grants.baseAligned, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mem₁] using grants.codeExec
    · rfl
    · exact Nat.mod_one _
    · simpa only [LeafImage.target, locator, leaf, dst₁] using grants.targetAligned
    · simpa only [LeafImage.target, locator, leaf, dst₁, mem₁] using grants.targetWrite
  have code₁ : loaded riscvInstructions base (execute front s) := by
    simpa only [loaded, mem₁] using code
  obtain ⟨b, middle⟩ := leaf_fragment locator locator_checked (by rw [pc₁, pc]; rfl) code₁ locatorGrants
  have sequence : execute locate (execute front s) = execute prepare s := by rw [prepare_shape, execute_append]
  rw [sequence] at middle
  obtain ⟨_, _, pool, _, dst, _, mem, nextPC⟩ := prepare_effect s
  change (execute prepare s).mem = s.mem at mem
  have code₂ : loaded riscvInstructions base (execute prepare s) := by
    simpa only [loaded, mem] using code
  have poolGrants : LeafGrants pooled base (execute prepare s) := by
    refine ⟨grants.baseAligned, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [mem] using grants.codeExec
    · change (execute prepare s).mem.canRead ((execute prepare s).reg 16#5) 32 = true
      rw [mem, pool, pc]
      exact poolRead
    · change ((execute prepare s).reg 16#5).toNat % 8 = 0
      rw [pool, pc]
      exact poolAligned
    · simpa only [LeafImage.target, leaf, pooled, dst] using grants.targetAligned
    · simpa only [LeafImage.target, leaf, pooled, dst, mem] using grants.targetWrite
  obtain ⟨c, finish⟩ := leaf_fragment pooled tail_checked (by rw [nextPC, pc]; rfl) code₂ poolGrants
  have fullSequence : execute program s = execute tailCode (execute prepare s) := by
    rw [phases, execute_append, prepare_shape]
  refine ⟨a, b, c, ⟨entry, middle, ?_⟩⟩
  rw [fullSequence]
  exact finish

theorem path_public {base : Addr} {s t : CPU} {a b c d e f : List (List Access)}
    (one : Path base s a b c) (other : Path base t d e f)
    (same : SameLeafAddresses leaf s t) : (a ++ b) ++ c = (d ++ e) ++ f := by
  have first := leaf_fragment_public leaf one.first other.first same first_checked
  obtain ⟨pcS, dstS, linkS, spS, _⟩ := front_frame s
  obtain ⟨pcT, dstT, linkT, spT, _⟩ := front_frame t
  have address : s.reg 11#5 = t.reg 11#5 := same.state
  have middlePublic : SameLeafAddresses locator (execute front s) (execute front t) := by
    refine ⟨?_, linkS.trans (same.link.trans linkT.symm), spS.trans (same.stack.trans spT.symm), ?_, ?_⟩
    · rw [pcS, pcT, same.pc]
    · change (execute front s).reg 11#5 = (execute front t).reg 11#5
      rw [dstS, dstT, address]
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  have middle := leaf_fragment_public locator one.locatePool other.locatePool middlePublic locator_checked
  obtain ⟨_, _, poolS, _, baseS, retS, _, nextS⟩ := prepare_effect s
  obtain ⟨_, _, poolT, _, baseT, retT, _, nextT⟩ := prepare_effect t
  have tailPublic : SameLeafAddresses pooled (execute prepare s) (execute prepare t) := by
    refine ⟨?_, retS.trans (same.link.trans retT.symm),
      (prepare_stack s).trans (same.stack.trans (prepare_stack t).symm), ?_, ?_⟩
    · rw [nextS, nextT, same.pc]
    · change (execute prepare s).reg 11#5 = (execute prepare t).reg 11#5
      rw [baseS, baseT, address]
    · change (execute prepare s).reg 16#5 = (execute prepare t).reg 16#5
      rw [poolS, poolT, same.pc]
  have last := leaf_fragment_public pooled one.finish other.finish tailPublic tail_checked
  rw [first, middle, last]

def localClobbers : List Reg := [6, 7, 10, 12, 13, 14, 15, 16, 28, 29, 30]

private def localTargets (op : Op) : Bool :=
  match op.target with
  | none => true
  | some r => localClobbers.contains r

private theorem execute_frame (ops : List Op) (s : CPU) (safe : ops.all localTargets = true)
    (r : Reg) (preserved : r ∉ localClobbers) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => simp [execute]
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have avoids : op.target ≠ some r := by
      intro writes
      have included := safe.1
      simp only [localTargets, writes] at included
      exact preserved (List.contains_iff_mem.mp included)
    simp only [execute, List.foldl_cons]
    simpa only [execute] using (ih _ safe.2).trans (op.keeps_register s r avoids)

set_option maxRecDepth 8192 in
theorem native_registers (s : CPU) (r : Reg) (preserved : r ∉ localClobbers) :
    (execute program s).reg r = s.reg r :=
  execute_frame program s (by decide +kernel) r preserved

end Crypto.KzgFrNeg.RISCV64
