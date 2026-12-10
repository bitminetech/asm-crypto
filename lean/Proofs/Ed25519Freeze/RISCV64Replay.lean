import Proofs.Ed25519Freeze.RISCV64Code
import Proofs.Poly1305.RISCV64LeafPath
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.Ed25519.Freeze.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Poly1305.RISCV64 (Op execute LeafImage LeafGrants SameLeafAddresses Replay loaded
  checkLeafPath leaf_fragment leaf_fragment_public)

def leaf : LeafImage := ⟨riscvInstructions, 10#5, 11#5, 32, 32, .double⟩

def prefixCode : List Op := loads ++ fold ++ fold ++ addOffset ++ select ++ stores
def suffix : List Op := [success, scalar .ret 2]
def suffixImage : LeafImage := ⟨riscvInstructions, 0#5, 11#5, 0, 0, .byte⟩

set_option maxRecDepth 8192 in
theorem prefix_checked : checkLeafPath leaf 0 prefixCode = true := by decide +kernel

theorem suffix_checked : checkLeafPath suffixImage 180 suffix = true := by decide +kernel

theorem program_parts : program = prefixCode ++ suffix := by simp [program, prefixCode, suffix, List.append_assoc]

private theorem prefix_pc (s : CPU) : (execute prefixCode s).pc = s.pc + 180#64 := by
  simp (config := {decide := true}) [prefixCode, loads, fold, addOffset, select, selectLimb, stores,
    execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.write, BitVec.add_assoc]

section
attribute [local irreducible] execute

private theorem replay_perms {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (run : Replay riscvInstructions base s code events t) : ∀ p, t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => intro p; rfl
  | @step s t op tail events fetch access rest ih =>
    intro p
    exact (ih p).trans (op.permissions s p)

private theorem replay_image {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (run : Replay riscvInstructions base s code events t) (image : loaded riscvInstructions base s)
    (exec : s.mem.canExec base leaf.size = true) : loaded riscvInstructions base t := by
  induction run with
  | nil => exact image
  | @step s t op tail events fetch access rest ih =>
    apply ih
    · intro i hi
      have executable := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp exec i hi
      have blocked : ((s.mem.perm (base + BitVec.ofNat 64 i)).w && !(s.mem.perm (base + BitVec.ofNat 64 i)).x) = false := by simp [executable]
      change UInt8.ofBitVec ((op.step s).mem.read8 _) = _
      rw [Crypto.ARM64.Imported.read8_of_cell _ (op.protected_cell s _ access blocked)]
      exact image i hi
    · have eq := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base leaf.size
      simpa only [Arm64.Memory.canExec, eq] using exec

private theorem kept (s : CPU) (r : Reg) (safe : ∀ op ∈ prefixCode, op.target ≠ some r)
    {base : Addr} {events : List (List Access)}
    (run : Replay riscvInstructions base s prefixCode events (execute prefixCode s)) :
    (execute prefixCode s).reg r = s.reg r := run.keeps_register r safe

structure Path (base : Addr) (s : CPU) (a b : List (List Access)) : Prop where
  first : Replay riscvInstructions base s prefixCode a (execute prefixCode s)
  last : Replay riscvInstructions base (execute prefixCode s) suffix b (execute program s)

theorem Path.full {base : Addr} {s : CPU} {a b} (run : Path base s a b) :
    Replay riscvInstructions base s program (a ++ b) (execute program s) := by
  rw [program_parts]
  exact run.first.append run.last

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem split_path {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded riscvInstructions base s)
    (grants : LeafGrants leaf base s) : ∃ a b, Path base s a b := by
  obtain ⟨a, first⟩ := leaf_fragment leaf prefix_checked (by simpa using pc) code grants
  let mid := execute prefixCode s
  have keep : mid.reg 11#5 = s.reg 11#5 := kept s 11 (by decide +kernel) first
  have perm := replay_perms first
  have executable : mid.mem.canExec base suffixImage.size = true := by
    change mid.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions) = true
    have eq := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perm (·.x) base (Crypto.Keccak256.byteLength riscvInstructions)
    change mid.mem.allPerm (fun p => p.x) base (Crypto.Keccak256.byteLength riscvInstructions) = true
    rw [eq]
    exact grants.codeExec
  have nextGrant : LeafGrants suffixImage base mid := by
    refine ⟨grants.baseAligned, executable, rfl, Nat.mod_one _, ?_, rfl⟩
    simpa only [LeafImage.target, suffixImage, leaf, keep] using grants.targetAligned
  have image := replay_image first code grants.codeExec
  obtain ⟨b, last⟩ := leaf_fragment suffixImage suffix_checked (by rw [prefix_pc, pc]) image nextGrant
  refine ⟨a, b, first, ?_⟩
  have grouped : execute program s = execute suffix mid := by rw [program_parts, Crypto.Poly1305.RISCV64.execute_append]
  simpa only [grouped] using last

set_option maxRecDepth 8192 in
theorem path_public {base : Addr} {s t : CPU} {a b c d : List (List Access)}
    (one : Path base s a b) (two : Path base t c d)
    (same : SameLeafAddresses leaf s t) : a ++ b = c ++ d := by
  have first := leaf_fragment_public leaf one.first two.first same prefix_checked
  have keep (r : Reg) (safe : ∀ op ∈ prefixCode, op.target ≠ some r) (eq : s.reg r = t.reg r) :
      (execute prefixCode s).reg r = (execute prefixCode t).reg r :=
    (kept s r safe one.first).trans (eq.trans (kept t r safe two.first).symm)
  have ending : SameLeafAddresses suffixImage (execute prefixCode s) (execute prefixCode t) := by
    refine ⟨?_, keep 1 (by decide +kernel) same.link, keep 2 (by decide +kernel) same.stack,
      keep 11 (by decide +kernel) same.state, ?_⟩
    · exact (prefix_pc s).trans ((congrArg (· + 180#64) same.pc).trans (prefix_pc t).symm)
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  have last := leaf_fragment_public suffixImage one.last two.last ending suffix_checked
  rw [first, last]

theorem path {base : Addr} (s : CPU) (pc : s.pc = base) (code : loaded riscvInstructions base s)
    (grants : LeafGrants leaf base s) : ∃ events, Replay riscvInstructions base s program events (execute program s) := by
  obtain ⟨a, b, run⟩ := split_path s pc code grants
  exact ⟨a ++ b, run.full⟩

end

def localClobbers : List Reg := [5, 6, 10, 13, 14, 15, 16, 28, 29, 30, 31]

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

set_option maxRecDepth 8192 in
theorem native_registers (s : CPU) (r : Reg) (preserved : r ∉ localClobbers) :
    (execute program s).reg r = s.reg r :=
  execute_frame program s (by decide +kernel) r preserved

end Crypto.Ed25519.Freeze.RISCV64
