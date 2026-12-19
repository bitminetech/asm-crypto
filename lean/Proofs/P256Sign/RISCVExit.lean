import Proofs.P256Sign.Exit
import Proofs.P256Sign.RISCVReduction

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.P256.ModAdd.RISCV64 (flagWord)
open Crypto.P256.PublicKey (orderWords orderWords_value)

set_option maxRecDepth 18000
set_option maxHeartbeats 3600000

def exhaustion : List Op :=
  [scalar (.addi 10 0 22) 2, scalar (.branch .eq 20 0 0x1a8) 4]

def fetchWords (off : Addr) (width : Nat) : List Op :=
  [scalar (.load .double 14 2 off) width,scalar (.load .double 15 2 (off + 8#64)) width,
   scalar (.load .double 16 2 (off + 16#64)) width,scalar (.load .double 17 2 (off + 24#64)) width]

def recovery := fetchWords 128 2 ++ reduction

theorem exit_bytes :
    span 720 2 = exhaustion ∧ span 722 38 = recovery ∧ span 828 4 = fetchWords 160 2 ∧
    span 597 4 = fetchWords 712 4 ∧ span 689 4 = fetchWords 808 4 := by decide +kernel

structure Terminal (s t : CPU) (code jump : Addr) : Prop where
  status : t.reg 10 = code
  pc : t.pc = s.pc + jump
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ 10#5 → t.reg r = s.reg r

private theorem terminal (s : CPU) (b : Bool) (reg : Reg) (code delta : Addr) (ne : reg ≠ 10#5)
    (flag : s.reg reg = bit64 b) :
    Terminal s (runOps [scalar (.addi 10 0 code) 2, scalar (.branch .eq reg 0 delta) 4] s)
      code (if b then 6#64 else 2#64 + delta) := by
  have step (x : CPU) : (x.advance 2).reg reg = x.reg reg := rfl
  have get : ((s.advance 2).put 10 code).reg reg = bit64 b := by
    rw [Crypto.RISCV64.reg_put]
    simp [ne,step,flag]
    intro e; subst reg; exact flag
  have go : runOps [scalar (.addi 10 0 code) 2, scalar (.branch .eq reg 0 delta) 4] s =
      { (s.put 10 code) with pc := s.pc + if b then 6#64 else 2#64 + delta } := by
    simp only [runOps,List.foldl_cons,List.foldl_nil,scalar,Crypto.Poly1305.RISCV64.scalar,
      Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,Crypto.RISCV64.reg_zero]
    cases b <;> simp [bit64,CPU.advance,CPU.put,BitVec.add_assoc] at get ⊢ <;> simp [get]
  rw [go]
  refine ⟨?_,rfl,rfl,?_⟩
  · change (s.put 10 code).reg 10 = code
    simp [Crypto.RISCV64.reg_put]
  · intro r h
    change (s.put 10 code).reg r = _
    rw [Crypto.RISCV64.reg_put]
    simp [h]
    intro e; subst r; rfl

theorem exhaustion_effect (s : CPU) (full : Bool) (flag : s.reg 20 = bit64 full) :
    Terminal s (runOps exhaustion s) 22 (if full then 6#64 else 0x1aa#64) :=
  terminal s full 20 22 0x1a8 (by decide) flag

structure Fetched (s t : CPU) (off : Addr) (width : Nat) : Prop where
  words : scalarWords t = wordsAt s (s.reg 2 + off)
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * width)
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  table : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  valid : t.reg 22 = s.reg 22
  selected : t.reg 20 = s.reg 20

theorem fetch_effect (s : CPU) (off : Addr) (width : Nat) :
    Fetched s (runOps (fetchWords off width) s) off width := by
  constructor
  all_goals simp (config := {decide := true}) [fetchWords,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.put,CPU.reg,Crypto.RISCV64.Width.load,wordsAt,scalarWords,BitVec.add_assoc]
  rw [show 4 * width = width + (width + (width + width)) by omega]
  simp [BitVec.ofNat_add]

structure Recovery (s t : CPU) : Prop where
  pc : t.pc = s.pc + 142#64
  words : scalarWords t = reduceOrder (wordsAt s (s.reg 2 + 128#64))
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  pool : t.reg 25 = s.reg 25
  output : t.reg 19 = s.reg 19

attribute [local irreducible] runOps

theorem recovery_effect (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    Recovery s (runOps recovery s) := by
  let a := runOps (fetchWords 128 2) s
  have f : Fetched s a 128 2 := fetch_effect s 128 2
  have h : wordsAt a (a.reg 25) = orderWords := by
    rw [f.table]; simp only [wordsAt,f.memory]; exact table
  obtain ⟨w,k⟩ := reduction_effect a h
  rw [recovery,run_append]
  refine ⟨?_,w.trans (congrArg reduceOrder f.words),k.memory.trans f.memory,k.stack.trans f.stack,
    k.r25.trans f.table,k.r19.trans f.output⟩
  rw [k.pc,f.pc,BitVec.add_assoc]; rfl

end Crypto.P256.Sign.RISCV64
