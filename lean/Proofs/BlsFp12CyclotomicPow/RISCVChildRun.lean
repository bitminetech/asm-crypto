import Proofs.BlsFp12CyclotomicPow.RISCVRunning
import Proofs.BlsFp12CyclotomicPow.RISCVSquare
import Proofs.BlsFp12CyclotomicPow.RISCVRestore

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access Instruction reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Mul (values element toFp12 fromFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_recover values_canonical)
open EthLib.Cryptography.Bls (Fp12)

inductive Child where
  | square | multiply deriving DecidableEq

def Child.op : Child → Op
  | .square => callSquare
  | .multiply => callMultiply

def Child.address (k : Child) (s : CPU) : Addr :=
  match k with
  | .square => (squareAnchor s).pc
  | .multiply => (multiplyAnchor s).pc

def Child.offset : Child → Nat
  | .square => riscvSquareOffset
  | .multiply => riscvMultiplyOffset

def Child.delta : Child → Int
  | .square => riscvSquareDelta
  | .multiply => riscvMultiplyDelta

def Child.args : Child → List Op
  | .square => squareArgs
  | .multiply => multiplyArgs

def Child.argsOffset : Child → Nat
  | .square => 0x8c
  | .multiply => 0xa0

def Child.resume (k : Child) : Nat := k.offset + 4

def Child.apply (k : Child) (a b : Fp12) : Fp12 :=
  match k with | .square => a.cyclotomicSquare | .multiply => a * b


structure ArgsSem (s out : CPU) (k : Child) : Prop where
  a0 : out.reg 10#5 = if k = .square then s.reg 9#5 else s.reg 2#5
  a1 : out.reg 11#5 = if k = .square then s.reg 2#5 else s.reg 18#5
  a2 : k = .multiply → out.reg 12#5 = s.reg 9#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  stack : out.reg 2#5 = s.reg 2#5
  mem : out.mem = s.mem
  pc : out.pc = s.pc + BitVec.ofNat 64 (k.offset - k.argsOffset)

private theorem args_registers (s : CPU) (k : Child) :
    execute k.args s =
      match k with
      | .square => (((s.advance 2).put 10#5 (s.reg 9#5)).advance 2).put 11#5 (s.reg 2#5)
      | .multiply => (((((s.advance 2).put 10#5 (s.reg 2#5)).advance 2).put 11#5 (s.reg 18#5)).advance 2).put 12#5 (s.reg 9#5) := by
  cases k <;> simp (config := {decide := true}) [Child.args, squareArgs, multiplyArgs, execute, scalar_step,
    Instruction.step, reg_put, reg_advance, Crypto.RISCV64.reg_zero, CPU.reg, CPU.put, CPU.advance]

theorem args_effect (s : CPU) (k : Child) : ArgsSem s (execute k.args s) k := by
  rw [args_registers s k]
  cases k <;> refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals dsimp only
  all_goals
    try solve | simp (config := {decide := true}) [reg_put, reg_advance, CPU.advance,
      CPU.put, CPU.reg, BitVec.add_assoc, Child.offset, Child.argsOffset, riscvSquareOffset, riscvMultiplyOffset]
  all_goals
    first
    | exact (fun h => Child.noConfusion h)
    | intro i
      have avoid : ∀ j : Fin 13, (frameSlot j.val).register ≠ 0#5 ∧ (frameSlot j.val).register ≠ 10#5 ∧
          (frameSlot j.val).register ≠ 11#5 ∧ (frameSlot j.val).register ≠ 12#5 := by decide +kernel
      obtain ⟨z, a0, a1, a2⟩ := avoid i
      have zzero : (frameSlot i.val).register ≠ 0 := z
      simp only [reg_put, reg_advance, z, zzero, a0, a1, a2, if_false]

theorem args_check (k : Child) : checkFragment k.argsOffset k.args = true := by cases k <;> decide +kernel

theorem args_grants (k : Child) (s : CPU) : DataGrants k.args s := by
  cases k
  · exact ⟨rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, rfl, trivial⟩

theorem call_step (s : CPU) (k : Child) :
    k.op.step s = {(s.put 1#5 (s.pc + 4#64)) with pc := s.pc + BitVec.ofInt 64 (k.delta - k.offset)} := by
  cases k <;> rfl

theorem child_decode (k : Child) : decodeAt k.offset = some k.op := by cases k <;> decide +kernel

theorem return_even (p : Addr) (even : p.toNat % 2 = 0) (n : Nat) (shift : n % 2 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, even,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), shift]


def Child.src : Child → CPU → Region
  | .square => resultRegion
  | .multiply => scratch

def Child.dst : Child → CPU → Region
  | .square => scratch
  | .multiply => resultRegion

structure CallResult (start before out : CPU) (kind : Child) (a : Fp12) : Prop where
  state : Running start out
  pc : out.pc = start.pc + BitVec.ofNat 64 kind.resume
  idx : out.reg 20#5 = before.reg 20#5
  value : values out.mem (kind.dst start).base = fromFp12 a

structure Prepared (start before child : CPU) (k : Child) (a : Fp12) : Prop where
  facts : ChildContext start child
  loc : child.pc = k.address start
  continuation : child.reg 1#5 = start.pc + BitVec.ofNat 64 k.resume
  first : child.reg 10#5 = (k.src start).base
  second : child.reg 11#5 = (if k = .square then scratch start else baseRegion start).base
  third : k = .multiply → child.reg 12#5 = (resultRegion start).base
  value : values child.mem (k.src start).base = fromFp12 a
  ptr : Pointers start child
  count : child.reg 20#5 = before.reg 20#5

def callTrace (start s : CPU) (k : Child) :=
  observations k.args s ++ [[Access.fetch (start.pc + BitVec.ofNat 64 k.offset) 4]]

theorem prepare {base : Addr} (c : Invocation base) (s : CPU) (k : Child) (a : Fp12)
    (ready : Running c.cpu s) (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 k.argsOffset)
    (val : values s.mem (k.src c.cpu).base = fromFp12 a) :
    ∃ child, Path c.cpu s (callTrace c.cpu s k) child ∧ Prepared c.cpu s child k a := by
  let args := execute k.args s
  let entered := k.op.step args
  have effect := args_effect s k
  have argsContext := ready.context.of_mem_eq effect.mem
  have ar := fragment_observations (args_check k) pc (ready.context.placed c) (args_grants k s)
  have pos : args.pc = c.cpu.pc + BitVec.ofNat 64 k.offset := by
    rw [effect.pc, pc, BitVec.add_assoc]
    cases k <;> rfl
  have located : entered.pc = k.address c.cpu := by
    change (k.op.step args).pc = _
    rw [call_step, pos]
    cases k <;> simp only [Child.address, Child.delta, Child.offset, squareAnchor, multiplyAnchor, BitVec.add_assoc]
    all_goals rfl
  have mem : entered.mem = args.mem := by change (k.op.step args).mem = _; rw [call_step]; rfl
  have continuation : entered.reg 1#5 = c.cpu.pc + BitVec.ofNat 64 k.resume := by
    change (k.op.step args).reg 1#5 = _
    rw [call_step]
    change (args.put 1#5 (args.pc + 4#64)).reg 1#5 = _
    rw [reg_put, if_neg (by decide : ¬(1#5 : Reg) = 0), if_pos rfl, pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have preserve (r : Reg) (away : r ≠ 1#5) : entered.reg r = args.reg r := by
    change (k.op.step args).reg r = _
    rw [call_step]
    change (args.put 1#5 (args.pc + 4#64)).reg r = _
    rw [reg_put, if_neg away]
    split
    · rename_i z
      rw [z, Crypto.RISCV64.reg_zero]
    · rfl
  let p := argsContext.placed c
  have allowed : (k.op.accesses args).all (Access.permitted args.mem) = true := by
    have fetched := p.fetch_permitted k.offset 4 pos (by cases k <;> decide +kernel) (by cases k <;> decide)
    cases k <;> simpa [Child.op, callSquare, callMultiply, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses] using fetched
  have jump := step_at p k.offset k.op pos (by cases k <;> decide) (child_decode k) allowed
  have jumpPath : Path c.cpu args [k.op.accesses args] entered := by
    simpa using Path.wrapper p.loaded (p.execute .wrapper) jump (.nil entered)
  have ctx := argsContext.of_mem_eq mem

  have sp := (preserve 2#5 (by decide)).trans (effect.stack.trans ready.pointers.sp)
  have saved (j : Fin 13) (notLink : (frameSlot j.val).register ≠ 1#5) :=
    (preserve _ notLink).trans (effect.saved j)
  have seen : k.op.accesses args = [Access.fetch args.pc 4] := by cases k <;> rfl
  rw [seen,pos] at jumpPath
  refine ⟨entered,ar.append jumpPath,⟨ctx,sp,?_⟩,located,continuation,
    (preserve _ (by decide)).trans (effect.a0.trans ?_),
    (preserve _ (by decide)).trans (effect.a1.trans ?_),?_,?_,
    ⟨(saved 2 (by decide)).trans ready.pointers.dst,(saved 3 (by decide)).trans ready.pointers.src,
    (saved 4 (by decide)).trans ready.pointers.exponent,sp⟩,saved 5 (by decide)⟩
  · rw [continuation]; exact return_even _ (c.placed.even .wrapper) _ (by cases k <;> decide)
  · cases k
    · exact ready.pointers.dst
    · exact ready.pointers.sp
  · cases k
    · exact ready.pointers.sp
    · exact ready.pointers.src
  · exact fun h => (preserve _ (by decide)).trans ((effect.a2 h).trans ready.pointers.dst)
  · rw [mem,effect.mem]; exact val
end Crypto.BlsFp12CyclotomicPow.RISCV64
