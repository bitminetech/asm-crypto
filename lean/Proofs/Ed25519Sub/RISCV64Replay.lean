import Proofs.Ed25519Sub.RISCV64Result
import Proofs.Poly1305.RISCV64LeafPath

namespace Crypto.Ed25519.Sub.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute LeafImage LeafGrants SameLeafAddresses Replay loaded
  checkLeafPath leaf_fragment leaf_fragment_public)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.Curve25519Sub.RISCV64 (fold sub)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

def leftLeaf : LeafImage := ⟨instructions, 10#5, 12#5, 32, 32, .double⟩
def rightLeaf : LeafImage := ⟨instructions, 11#5, 12#5, 32, 32, .double⟩

def tailCode : List Op := fold ++ fold ++ stores ++ [scalar (.addi 10 0 0) 2, scalar .ret 2]

set_option maxRecDepth 81108 in
theorem left_checked : checkLeafPath leftLeaf 0 loads = true := by decide +kernel

set_option maxRecDepth 81108 in
theorem right_checked : checkLeafPath rightLeaf 12 difference = true := by decide +kernel

set_option maxRecDepth 81108 in
theorem tail_checked : checkLeafPath rightLeaf 104 tailCode = true := by decide +kernel

def afterLeft (s : CPU) := execute loads s
def afterRight (s : CPU) := execute difference (afterLeft s)

private theorem afterLeft_pc (s : CPU) : (afterLeft s).pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [afterLeft, loads, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

set_option maxRecDepth 81108 in
theorem afterRight_pc (s : CPU) : (afterRight s).pc = s.pc + 104#64 := by
  have pcStep (current : CPU) (d : Reg) (off : Addr) :
      (execute (differenceWord d off) current).pc = current.pc + 24#64 := by
    simp (config := {decide := true}) [differenceWord, sub, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance,
      BitVec.add_assoc]
  have firstPC (current : CPU) : (execute first current).pc = current.pc + 20#64 := by
    simp (config := {decide := true}) [first, sub, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
  simp only [afterRight, difference, List.append_assoc, execute_append, pcStep, firstPC, afterLeft_pc, BitVec.add_assoc]
  rfl

theorem prefix_registers (s : CPU) (r : Reg) (outside : r ∉ [5, 7, 10, 13, 14, 15, 16, 29]) :
    (afterLeft s).reg r = s.reg r ∧ (afterRight s).reg r = s.reg r := by
  obtain ⟨_, carry, keepLeft⟩ := load_effect s
  obtain ⟨_, keepRight⟩ := difference_effect (afterLeft s) carry
  have left := keepLeft.2 r (fun h => outside (show r ∈ [5, 7, 10] ++ [13, 14, 15, 16, 29] from
    List.mem_append.mpr (Or.inr h)))
  exact ⟨left, (keepRight.2 r outside).trans left⟩

private theorem prefixMemory (s : CPU) :
    (afterLeft s).mem = s.mem ∧ (afterRight s).mem = s.mem := by
  obtain ⟨_, carry, keepLeft⟩ := load_effect s
  obtain ⟨_, keepRight⟩ := difference_effect (afterLeft s) carry
  exact ⟨keepLeft.1, keepRight.1.trans keepLeft.1⟩

private theorem append_run {base : Addr} {a b c : CPU} {xs ys : List Op} {es fs : List (List Access)}
    (front : Replay instructions base a xs es b)
    (back : Replay instructions base b ys fs c) :
    Replay instructions base a (xs ++ ys) (es ++ fs) c := by
  induction front with
  | nil => exact back
  | step fetched grants _ ih => exact .step fetched grants (ih back)

structure Path {base : Addr} (s : CPU) (left right endEvents : List (List Access)) : Prop where
  loads : Replay instructions base s loads left (afterLeft s)
  sums : Replay instructions base (afterLeft s) difference right (afterRight s)
  tail : Replay instructions base (afterRight s) tailCode endEvents (execute program s)

theorem Path.full {base : Addr} {s : CPU} {a b c : List (List Access)} (p : Path (base := base) s a b c) :
    Replay instructions base s program (a ++ b ++ c) (execute program s) := by
  have all := append_run (append_run p.loads p.sums) p.tail
  simpa only [program, tailCode, List.append_assoc] using all

private theorem right_grants {base : Addr} {s : CPU}
    (entered : LeafGrants rightLeaf base s) (q : CPU)
    (mem : q.mem = s.mem) (src : q.reg 11#5 = s.reg 11#5) (dst : q.reg 12#5 = s.reg 12#5) :
    LeafGrants rightLeaf base q := by
  have source : rightLeaf.source q = rightLeaf.source s := src
  have target : rightLeaf.target q = rightLeaf.target s := dst
  refine ⟨entered.baseAligned, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem]; exact entered.codeExec
  · rw [source, mem]; exact entered.sourceRead
  · rw [source]; exact entered.sourceAligned
  · rw [target]; exact entered.targetAligned
  · rw [target, mem]; exact entered.targetWrite

private theorem loaded_after {base : Addr} {s t : CPU} (code : loaded instructions base s)
    (mem : t.mem = s.mem) : loaded instructions base t := by
  intro i hi
  change UInt8.ofBitVec (t.mem.read8 _) = _
  rw [mem]
  exact code i hi

set_option maxRecDepth 81108 in
theorem path {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded instructions base s)
    (left : LeafGrants leftLeaf base s) (right : LeafGrants rightLeaf base s) :
    ∃ a b c, Path (base := base) s a b c := by
  obtain ⟨a, loaded⟩ := leaf_fragment leftLeaf left_checked (by simpa using pc) code left
  obtain ⟨memA, memB⟩ := prefixMemory s
  have rightA := right_grants right (afterLeft s) memA
    (prefix_registers s 11 (by decide)).1 (prefix_registers s 12 (by decide)).1
  have rightB := right_grants right (afterRight s) memB
    (prefix_registers s 11 (by decide)).2 (prefix_registers s 12 (by decide)).2
  obtain ⟨b, summed⟩ := leaf_fragment rightLeaf right_checked
    (by rw [afterLeft_pc, pc]) (loaded_after code memA) rightA
  obtain ⟨c, folded⟩ := leaf_fragment rightLeaf tail_checked
    (by rw [afterRight_pc, pc]) (loaded_after code memB) rightB
  refine ⟨a, b, c, loaded, summed, ?_⟩
  simpa only [program, tailCode, afterRight, afterLeft, List.append_assoc, execute_append] using folded

structure SameAddress (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  result : s.reg 12#5 = t.reg 12#5
  left : s.reg 10#5 = t.reg 10#5
  right : s.reg 11#5 = t.reg 11#5

theorem path_public {base : Addr} {s t : CPU} {a b c aa bb cc : List (List Access)}
    (first : Path (base := base) s a b c) (second : Path (base := base) t aa bb cc)
    (same : SameAddress s t) : a ++ b ++ c = aa ++ bb ++ cc := by
  have leftPublic : SameLeafAddresses leftLeaf s t :=
    ⟨same.pc, same.link, same.stack, same.result, same.left⟩
  have aEq := leaf_fragment_public leftLeaf first.loads second.loads leftPublic left_checked
  have regsA (r : Reg) (outside : r ∉ [5, 7, 10, 13, 14, 15, 16, 29]) (agree : s.reg r = t.reg r) :
      (afterLeft s).reg r = (afterLeft t).reg r :=
    ((prefix_registers s r outside).1.trans agree).trans (prefix_registers t r outside).1.symm
  have regsB (r : Reg) (outside : r ∉ [5, 7, 10, 13, 14, 15, 16, 29]) (agree : s.reg r = t.reg r) :
      (afterRight s).reg r = (afterRight t).reg r :=
    ((prefix_registers s r outside).2.trans agree).trans (prefix_registers t r outside).2.symm
  have rightPublic : SameLeafAddresses rightLeaf (afterLeft s) (afterLeft t) :=
    ⟨by rw [afterLeft_pc, afterLeft_pc, same.pc],
     regsA _ (by decide) same.link, regsA _ (by decide) same.stack,
     regsA _ (by decide) same.result, regsA _ (by decide) same.right⟩
  have tailPublic : SameLeafAddresses rightLeaf (afterRight s) (afterRight t) :=
    ⟨by rw [afterRight_pc, afterRight_pc, same.pc],
     regsB _ (by decide) same.link, regsB _ (by decide) same.stack,
     regsB _ (by decide) same.result, regsB _ (by decide) same.right⟩
  have bEq := leaf_fragment_public rightLeaf first.sums second.sums rightPublic right_checked
  have cEq := leaf_fragment_public rightLeaf first.tail second.tail tailPublic tail_checked
  rw [aEq, bEq, cEq]

def localClobbers : List Reg := [5, 6, 7, 10, 13, 14, 15, 16, 29]

private def localTargets (op : Op) : Bool :=
  match op.target with
  | none => true
  | some r => localClobbers.contains r

private theorem execute_frame (ops : List Op) (s : CPU) (safe : ops.all localTargets = true)
    (r : Reg) (preserved : r ∉ localClobbers) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    have avoids : op.target ≠ some r := by
      intro writes
      have included := safe.1
      simp only [localTargets, writes] at included
      exact preserved (List.contains_iff_mem.mp included)
    change (execute tail (op.step s)).reg r = s.reg r
    exact (ih _ safe.2).trans (op.keeps_register s r avoids)

set_option maxRecDepth 81108 in
theorem native_registers (s : CPU) (r : Reg) (preserved : r ∉ localClobbers) :
    (execute program s).reg r = s.reg r :=
  execute_frame program s (by decide +kernel) r preserved

end Crypto.Ed25519.Sub.RISCV64
