import Proofs.Secp256k1Sign.RISCVExitTrace
import Proofs.Secp256k1Sign.RISCVReduction

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo repeated_sub borrow_after_sub)
open Crypto.Secp256k1.PublicKey (orderWords)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

def halfOrder : Words :=
  ⟨0xdfe92f46681b20a0,0x5d576e7357a4501d,0xffffffffffffffff,0x7fffffffffffffff⟩

theorem half_value : halfOrder.value = order / 2 := by decide +kernel

def lowLt (d a b : Reg) : Op := .core (.core (.sltu d a b))
def lowSub (d a b : Reg) : Op := .core (.core (.core (.core (.sub d a b))))

def aboveNext (r : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 6 30 off) 4,lowLt 7 6 r,lowSub 28 6 r,lowLt 28 28 5,scalar (.or 5 7 28) 4]

def aboveHalf : List Op :=
  [scalar (.auipc 30 0x2000) 4,scalar (.addi 30 30 (-0x446#64)) 4,
   scalar (.load .double 6 30 0) 4,lowLt 5 6 14] ++
    aboveNext 15 8 ++ aboveNext 16 16 ++ aboveNext 17 24 ++ [lowSub 5 0 5]

def negateNext (r : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 6 25 off) 4,lowLt 30 6 r,lowSub r 6 r,
   lowLt 31 r 29,lowSub r r 29,scalar (.or 29 30 31) 4]

def negateScalar : List Op :=
  [scalar (.load .double 6 25 0) 4,lowLt 29 6 14,lowSub 14 6 14] ++
    negateNext 15 8 ++ negateNext 16 16 ++ negateNext 17 24

def lowLane (r : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 6 2 off) 2, scalar (.xor r r 6) 4, scalar (.and r r 5) 4,
    scalar (.xor r r 6) 4]

def chooseLow := lowLane 14 160 ++ lowLane 15 168 ++ lowLane 16 176 ++ lowLane 17 184
def normalize := (aboveHalf ++ negateScalar) ++ chooseLow

theorem low_bytes : span 771 57 = normalize := by decide +kernel

structure LowFrame (s t : CPU) (size : Nat) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 size
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  pool : t.reg 25 = s.reg 25

theorem above_effect (s : CPU) :
    let t := runOps aboveHalf s
    t.reg 5 = -flagWord (subLimbs (wordsAt s (s.pc + 0x1bba#64)) (scalarWords s)).2 ∧
    scalarWords t = scalarWords s ∧ LowFrame s t 80 := by
  refine ⟨?_,?_,?_⟩
  case' refine_3 => constructor
  all_goals simp (config := {decide := true}) [aboveHalf,aboveNext,runOps,scalar,
    Crypto.Poly1305.RISCV64.scalar,lowLt,lowSub,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,
    scalarWords,wordsAt,subLimbs,BitVec.add_assoc,-BitVec.toNat_sub,-BitVec.toNat_ofNat,-BitVec.toNat_or]
  all_goals simp only [single_borrow,sub_lo,borrow_after_sub]

theorem negate_effect (s : CPU) :
    let t := runOps negateScalar s
    scalarWords t = (subLimbs (wordsAt s (s.reg 25)) (scalarWords s)).1 ∧
    t.reg 5 = s.reg 5 ∧ LowFrame s t 84 := by
  refine ⟨?_,?_,?_⟩
  case' refine_3 => constructor
  all_goals simp (config := {decide := true}) [negateScalar,negateNext,runOps,scalar,
    Crypto.Poly1305.RISCV64.scalar,lowLt,lowSub,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,
    scalarWords,wordsAt,subLimbs,BitVec.add_assoc,-BitVec.toNat_sub,-BitVec.toNat_ofNat,-BitVec.toNat_or]
  all_goals simp only [single_borrow,sub_lo,repeated_sub,borrow_after_sub,true_and]

private theorem lane (a b : Addr) (take : Bool) :
    ((a ^^^ b) &&& -flagWord take) ^^^ b = if take then a else b := by
  rw [BitVec.xor_comm a b, BitVec.xor_comm _ b]
  simpa only [BitVec.zero_sub,selectWord,flagWord] using selectWord_eq take b a

theorem choose_low (s : CPU) (take : Bool) (mask : s.reg 5 = -flagWord take) :
    let t := runOps chooseLow s
    scalarWords t = (if take then scalarWords s else wordsAt s (s.reg 2 + 160#64)) ∧
    LowFrame s t 56 := by
  change s.regs[5] = -flagWord take at mask
  refine ⟨?_,?_⟩
  case' refine_2 => constructor
  all_goals simp (config := {decide := true}) [chooseLow,lowLane,runOps,scalar,
    Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,
    scalarWords,wordsAt,BitVec.add_assoc,mask,lane]
  cases take <;> rfl

theorem above_correct (s : Words) (h : s.value < order) :
    (if (subLimbs halfOrder s).2 then complement s else s) = lowWords s := by
  simp only [lowWords,borrow_limbs,complement_value h,half_value]
  have parity : order % 2 = 1 := by decide +kernel
  split <;> split <;> first | rfl | omega

attribute [local irreducible] runOps

theorem low_effect (s : CPU) (table : wordsAt s (s.reg 25) = orderWords)
    (half : wordsAt s (s.pc + 0x1bba#64) = halfOrder)
    (stored : wordsAt s (s.reg 2 + 160#64) = scalarWords s) (h : (scalarWords s).value < order) :
    let t := runOps normalize s
    scalarWords t = lowWords (scalarWords s) ∧ LowFrame s t 220 := by
  let a := runOps aboveHalf s
  let b := runOps negateScalar a
  obtain ⟨flag,x,ka⟩ := above_effect s
  obtain ⟨d,y,kb⟩ := negate_effect a
  have u : b.reg 5 = -flagWord (subLimbs halfOrder (scalarWords s)).2 := by
    rw [← half]; exact y.trans flag
  have n : wordsAt a (a.reg 25) = orderWords := by
    unfold a; rw [ka.pool,← table]; simp [wordsAt,ka.memory]
  have neg : scalarWords b = complement (scalarWords s) := by
    unfold b; rw [d,n]; unfold a; rw [x]; rfl
  have old : wordsAt b (b.reg 2 + 160#64) = scalarWords s := by
    have m : b.mem = s.mem := kb.memory.trans ka.memory
    have sp : b.reg 2 = s.reg 2 := kb.stack.trans ka.stack
    rw [sp,← stored]; simp [wordsAt,m]
  obtain ⟨out,kt⟩ := choose_low b _ u
  rw [normalize,run_append,run_append]
  refine ⟨out.trans ?_,?_,kt.memory.trans (kb.memory.trans ka.memory),
    kt.stack.trans (kb.stack.trans ka.stack),kt.output.trans (kb.output.trans ka.output),
    kt.pool.trans (kb.pool.trans ka.pool)⟩
  · rw [neg,old,above_correct _ h]
  · change (runOps chooseLow b).pc = _
    rw [kt.pc]; unfold b; rw [kb.pc]; unfold a; rw [ka.pc]; simp [BitVec.add_assoc]

theorem low_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (table : s.reg 25 = t.reg 25) : observations normalize s = observations normalize t := by
  change s.regs[2] = t.regs[2] at sp
  change s.regs[25] = t.regs[25] at table
  simp (config := {decide := true}) [normalize,aboveHalf,aboveNext,negateScalar,negateNext,chooseLow,
    lowLane,observations,lowLt,lowSub,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp,table]

end Crypto.Secp256k1.Sign.RISCV64
