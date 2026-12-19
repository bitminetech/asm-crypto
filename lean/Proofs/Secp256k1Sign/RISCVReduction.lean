import Proofs.Secp256k1Sign.Reduction
import Proofs.Secp256k1Sign.RISCVFrame

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants dataGrants_append)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo repeated_sub borrow_after_sub)
open Crypto.Secp256k1.PublicKey (order orderWords)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

set_option maxRecDepth 30000
set_option maxHeartbeats 8500000

private def less (dst lhs rhs : Reg) : Op := .core (.core (.sltu dst lhs rhs))
private def minus (dst lhs rhs : Reg) : Op := .core (.core (.core (.core (.sub dst lhs rhs))))

def subtractNext (dst r : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 30 25 off) 4, less 31 r 30, minus dst r 30,
   less 30 dst 29, minus dst dst 29, scalar (.or 29 31 30) 4]

def subtractOrder : List Op :=
  [scalar (.load .double 30 25 0) 4, less 29 14 30, minus 5 14 30] ++
    subtractNext 6 15 8 ++ subtractNext 7 16 16 ++ subtractNext 28 17 24

def selectLane (r diff : Reg) : List Op :=
  [scalar (.xor 30 diff r) 4, scalar (.and 30 30 29) 4, scalar (.xor r r 30) 4]

def chooseReduced : List Op :=
  [scalar (.addi 29 29 (-1#64)) 2] ++
    selectLane 14 5 ++ selectLane 15 6 ++ selectLane 16 7 ++ selectLane 17 28

def reduction := subtractOrder ++ chooseReduced

theorem reduction_bytes : span 223 34 = reduction ∧ span 601 34 = reduction := by decide +kernel

def delta (s : CPU) : Words := ⟨s.reg 5, s.reg 6, s.reg 7, s.reg 28⟩

structure Kept (n : Nat) (s t : CPU) : Prop where
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 n
  stack : t.reg 2 = s.reg 2
  r9 : t.reg 9 = s.reg 9
  r18 : t.reg 18 = s.reg 18
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r21 : t.reg 21 = s.reg 21
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem subtract_effect (s : CPU) :
    let t := execute subtractOrder s
    let d := subLimbs (scalarWords s) (wordsAt s (s.reg 25))
    delta t = d.1 ∧ t.reg 29 = flagWord d.2 ∧ scalarWords t = scalarWords s ∧ Kept 84 s t := by
  refine ⟨?_,?_,?_,?_⟩
  case' refine_4 => constructor
  all_goals simp (config := {decide := true})
    [subtractOrder, subtractNext, execute, scalar, Crypto.Poly1305.RISCV64.scalar, less, minus, Op.step,
     Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
     Crypto.AES128CTR.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
     scalarWords, wordsAt, delta, subLimbs, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc,
     -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  all_goals simp only [single_borrow, sub_lo, repeated_sub, borrow_after_sub, true_and]

theorem choose_effect (s : CPU) (b : Bool) (bit : s.reg 29 = flagWord b) :
    let t := execute chooseReduced s
    scalarWords t = (if b then scalarWords s else delta s) ∧ Kept 50 s t := by
  change s.regs[29] = flagWord b at bit
  refine ⟨?_,?_⟩
  case' refine_2 => constructor
  case' refine_1 => cases b
  all_goals simp (config := {decide := true})
    [chooseReduced, selectLane, execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step,
     Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
     Crypto.AES128CTR.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, scalarWords, delta, CPU.advance,
     CPU.put, CPU.reg, bit, flagWord, BitVec.add_assoc]
  all_goals
    have lane (x y : Addr) : x ^^^ ((y ^^^ x) &&& 0xffffffffffffffff#64) = y := by
      rw [BitVec.xor_comm y x]
      have allOnes (a : Addr) : a &&& 0xffffffffffffffff#64 = a := by bv_kernel
      rw [allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    simp [lane]

attribute [local irreducible] execute

theorem reduction_effect (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    let t := execute reduction s
    scalarWords t = reduceOrder (scalarWords s) ∧ Kept 134 s t := by
  obtain ⟨d,flag,x,a⟩ := subtract_effect s
  obtain ⟨w,b⟩ := choose_effect _ _ flag
  rw [reduction,run_append]
  refine ⟨?_,?_⟩
  · rw [w,x,d,table]; rfl
  · constructor
    · exact b.memory.trans a.memory
    · rw [b.pc, a.pc]; simp [BitVec.add_assoc]
    · exact b.stack.trans a.stack
    · exact b.r9.trans a.r9
    · exact b.r18.trans a.r18
    · exact b.r19.trans a.r19
    · exact b.r20.trans a.r20
    · exact b.r21.trans a.r21
    · exact b.r22.trans a.r22
    · exact b.r23.trans a.r23
    · exact b.r24.trans a.r24
    · exact b.r25.trans a.r25
    · exact b.r26.trans a.r26
    · exact b.r27.trans a.r27

theorem reduction_public {s t : CPU} (pc : s.pc = t.pc) (base : s.reg 25 = t.reg 25) :
    observations reduction s = observations reduction t := by
  have address : s.regs[25] = t.regs[25] := base
  simp (config := {decide := true}) [reduction, subtractOrder, subtractNext, chooseReduced, selectLane,
    observations, less, minus, scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, pc, address]

theorem decoded_hash (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    (scalarWords (execute (span 135 88 ++ span 223 34) s)).value =
      digestValue (digestAt s.mem (s.reg 18)) % order := by
  let t := execute (loadInput .hash) s
  have input : InputRead .hash s t := read_input _ _
  have n : wordsAt t (t.reg 25) = orderWords := by
    rw [input.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa only [wordsAt, input.memory] using table
  rw [hash_bytes, reduction_bytes.1, run_append, (reduction_effect t n).1, reduceOrder_value, input_value]
  simp [Source.address, Source.base, Source.off]

end Crypto.Secp256k1.Sign.RISCV64
