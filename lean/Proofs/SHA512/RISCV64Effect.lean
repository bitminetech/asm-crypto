import Proofs.SHA512.InitCode
import Proofs.Poly1305.RISCV64LeafPath
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.SHA512.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (.core (.scalar ⟨op, width⟩))

def begin0 : Op := scalar (.auipc 5 0x1000#64) 4
def begin1 : Op := scalar (.addi 5 5 (-0x520#64)) 4
def zeroCount : Op := scalar (.store .double 0 10 64#64) 4
def setStatus : Op := scalar (.addi 10 0 0#64) 2
def ret : Op := scalar .ret 2

def copyWord (i : Nat) : List Op :=
  let off := BitVec.ofNat 64 (8 * i)
  [scalar (.load .double 6 5 off) 4, scalar (.store .double 6 10 off) 4]

def copies : Nat → List Op
  | 0 => []
  | n + 1 => copies n ++ copyWord n

def startCode := [begin0, begin1]
def middleCode := copies 8 ++ [zeroCount]
def endCode := [setStatus, ret]

theorem code_parts : rvOps = startCode ++ middleCode ++ endCode := rfl

def buffer (s : CPU) := s.reg 10#5
def pool (s : CPU) := s.pc + 0xae0#64
def readIV (s : CPU) (i : Nat) := s.mem.read64 (pool s + BitVec.ofNat 64 (8 * i))
def outputWord (s : CPU) (i : Nat) := if i < 8 then readIV s i else 0#64
abbrev untouched (r : Reg) : Prop := r ≠ 5#5 ∧ r ≠ 6#5

def rvRun (s : CPU) := execute rvOps s

structure Operands (s : CPU) : Prop where
  separate : ∀ i < 8, ∀ j : Fin 8,
    72 ≤ (pool s + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val - buffer s).toNat

private theorem run_append (xs ys : List Op) (s : CPU) :
    execute (xs ++ ys) s = execute ys (execute xs s) := by simp [execute, List.foldl_append]

private theorem advance_put (s : CPU) (r : Reg) (value : Addr) (n : Nat) :
    (s.put r value).advance n = (s.advance n).put r value := rfl

private theorem advance_twice (s : CPU) (n m : Nat) :
    (s.advance n).advance m = s.advance (n + m) := by
  simp [CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

private theorem put_twice (s : CPU) (r : Reg) (v w : Addr) :
    (s.put r v).put r w = s.put r w := by simp [CPU.put, Vector.set_set]

theorem start_effect (s : CPU) :
    execute startCode s = (s.advance 8).put 5#5 (pool s) := by
  change (((s.advance 4).put 5#5 (s.pc + 0x1000#64)).advance 4).put 5#5
    (((s.advance 4).put 5#5 (s.pc + 0x1000#64)).reg 5#5 + (-0x520#64)) = _
  simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, ↓reduceIte, advance_put,
    advance_twice, put_twice, BitVec.add_assoc, pool]
  rfl

private theorem copy_effect (s : CPU) (i : Nat) :
    execute (copyWord i) s =
      ((s.advance 8).put 6#5 (s.mem.read64 (s.reg 5#5 + BitVec.ofNat 64 (8 * i)))).write
        (s.mem.write64 (buffer s + BitVec.ofNat 64 (8 * i)) (s.mem.read64 (s.reg 5#5 + BitVec.ofNat 64 (8 * i)))) := by
  let off := BitVec.ofNat 64 (8 * i)
  let value := s.mem.read64 (s.reg 5#5 + off)
  let loaded := (s.advance 4).put 6#5 value
  change (loaded.advance 4).write (loaded.mem.write64 (loaded.reg 10#5 + off) (loaded.reg 6#5)) = _
  have dst : loaded.reg 10#5 = buffer s := by simp [loaded, buffer]
  have loadedValue : loaded.reg 6#5 = value := by simp [loaded]
  rw [dst, loadedValue]
  simp only [loaded, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, advance_put, advance_twice]
  rfl

private structure Progress (s now : CPU) (count : Nat) : Prop where
  memory : now.mem = writeWords s.mem (buffer s) (readIV s) count
  source : now.reg 5#5 = pool s
  regs : ∀ r, untouched r → now.reg r = s.reg r

private theorem copy_all (s : CPU) (ops : Operands s) (n : Nat) (bound : n ≤ 8) :
    Progress s (execute (copies n) (execute startCode s)) n := by
  induction n with
  | zero =>
    change Progress s (execute startCode s) 0
    rw [start_effect]
    refine ⟨rfl, by simp, ?_⟩
    intro r h
    rw [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      subst r
      exact (Crypto.RISCV64.reg_zero _).symm
    · exact if_neg h.1
  | succ n ih =>
    rw [copies, run_append]
    let prev := execute (copies n) (execute startCode s)
    have facts : Progress s prev n := ih (by omega)
    rw [copy_effect]
    have addr : buffer prev = buffer s := facts.regs _ (by decide)
    have source : prev.mem.read64 (prev.reg 5#5 + BitVec.ofNat 64 (8 * n)) = readIV s n := by
      rw [facts.source, facts.memory]
      exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _
        ((by omega : 8 * n ≤ 72).trans (ops.separate n (by omega) j)))
    refine ⟨?_, ?_, ?_⟩
    · change (prev.mem.write64 _ _ ) = _
      rw [addr, source, facts.memory]
      rfl
    · change (((prev.advance 8).put 6#5 _).write _).reg 5#5 = _
      simpa (config := {decide := true}) only [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put,
        ↓reduceIte, Crypto.RISCV64.reg_advance] using facts.source
    · intro r stable
      by_cases root : r = 0
      · subst r
        exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
      · change (((prev.advance 8).put 6#5 _).write _).reg r = _
        simpa only [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, if_neg root, if_neg stable.2,
          Crypto.RISCV64.reg_advance] using facts.regs r stable

theorem zero_effect (s : CPU) :
    zeroCount.step s = (s.advance 4).write (s.mem.write64 (buffer s + 64#64) 0#64) := rfl

theorem end_effect (s : CPU) :
    execute endCode s = { (s.advance 2).put 10#5 0#64 with pc := s.reg 1#5 &&& 0xfffffffffffffffe#64 } := by
  let changed := (s.advance 2).put 10#5 (s.reg 0#5 + 0#64)
  change {changed with pc := changed.reg 1#5 &&& ~~~1#64} = _
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [changed, z]

attribute [local irreducible] copies

set_option maxRecDepth 8192 in
theorem rv_effect (s : CPU) (ops : Operands s) :
    let out := rvRun s
    out.mem = writeWords s.mem (buffer s) (outputWord s) 9 ∧
      out.reg 10#5 = 0#64 ∧ out.pc = s.reg 1#5 &&& 0xfffffffffffffffe#64 ∧
      (∀ r, untouched r → r ≠ 10#5 → out.reg r = s.reg r) := by
  let body := execute (copies 8) (execute startCode s)
  have copied := copy_all s ops 8 (by decide)
  change Progress s body 8 at copied
  have header (n : Nat) (bound : n ≤ 8) :
      writeWords s.mem (buffer s) (readIV s) n =
        writeWords s.mem (buffer s) (outputWord s) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [writeWords, ih (by omega), outputWord, if_pos (by omega : n < 8)]
  have run : rvRun s = execute endCode (zeroCount.step body) := by
    unfold rvRun
    rw [code_parts, run_append, run_append, middleCode, run_append]
    rfl
  rw [run, end_effect, zero_effect]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change body.mem.write64 (buffer body + 64#64) 0#64 = _
    rw [show buffer body = buffer s from copied.regs _ (by decide), copied.memory, header 8 (by decide)]
    rfl
  · change ((((body.advance 4).write _).advance 2).put 10#5 0#64).reg 10#5 = _
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, ↓reduceIte]
  · change ((body.advance 4).write _).reg 1#5 &&& _ = _
    exact congrArg (· &&& 0xfffffffffffffffe#64) (copied.regs _ (by decide))
  · intro r saved different
    by_cases root : r = 0
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · change ((((body.advance 4).write _).advance 2).put 10#5 0#64).reg r = _
      simpa only [Crypto.RISCV64.reg_put, if_neg root, if_neg different, Crypto.RISCV64.reg_write,
        Crypto.RISCV64.reg_advance] using copied.regs r saved

#print axioms rv_effect
end Crypto.SHA512.RISCV64
