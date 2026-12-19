import Proofs.Secp256k1Sign.RISCVExitTrace

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

def seedControl : List Op :=
  [scalar (.addi 20 0 0) 4, scalar (.addi 21 0 18) 4,
   scalar (.addi 6 0 0) 4, scalar (.addi 5 0 97) 4]

def countControl : List Op :=
  [scalar (.addi 21 21 (-1#64)) 4,scalar (.branch .eq 21 0 0x3a2) 4]

def testSeed : List Op :=
  [scalar (.addi 5 0 16) 4,scalar (.branch .ltu 21 5 32) 4]

def testFirst : List Op := [scalar (.branch .eq 21 5 12) 4]

def secondSeed : List Op :=
  [scalar (.addi 6 0 1) 2,scalar (.addi 5 0 97) 4,scalar (.jump (-0x6a#64)) 2]

def retryControl : List Op :=
  [scalar (.addi 6 0 0) 2,scalar (.addi 5 0 33) 4,scalar (.jump (-0x3f4#64)) 2]

theorem control_bytes : span 398 4 = seedControl ∧ span 436 2 = countControl ∧
    span 438 2 = testSeed ∧ span 440 1 = testFirst ∧ span 441 3 = secondSeed ∧
    span 717 3 = retryControl := by decide +kernel

structure ControlFrame (s t : CPU) : Prop where
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  saved : ∀ r : Reg, 18#5 ≤ r → r ≤ 27#5 → r ≠ 20#5 → r ≠ 21#5 → t.reg r = s.reg r

structure Header (s t : CPU) (seed : Bool) : Prop where
  frame : ControlFrame s t
  count : t.reg 21 = if seed then 18 else s.reg 21
  winner : t.reg 20 = if seed then 0 else s.reg 20
  sep : t.reg 6 = 0
  size : t.reg 5 = if seed then 97 else 33
  pc : t.pc = s.pc + if seed then 16#64 else -0x3ee#64

theorem header_effect (s : CPU) (seed : Bool) :
    Header s (runOps (if seed then seedControl else retryControl) s) seed := by
  cases seed <;> refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  all_goals try
    intro r lo hi a b
    have h5 : 5 ≠ r.toNat := by bv_omega
    have h6 : 6 ≠ r.toNat := by bv_omega
    have h20 : 20 ≠ r.toNat := by bv_omega
    have h21 : 21 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [seedControl,retryControl,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc, *]

structure Counted (s t : CPU) (n : Nat) : Prop where
  frame : ControlFrame s t
  count : t.reg 21 = BitVec.ofNat 64 n
  winner : t.reg 20 = s.reg 20
  pc : t.pc = s.pc + if n = 0 then 0x3a6#64 else 8#64

theorem count_effect (s : CPU) (n : Fin 18) (count : s.reg 21 = BitVec.ofNat 64 (n.val+1)) :
    Counted s (runOps countControl s) n.val := by
  change s.regs[21] = BitVec.ofNat 64 (n.val+1) at count
  have dec : BitVec.ofNat 64 (n.val+1) + 18446744073709551615#64 = BitVec.ofNat 64 n.val := by
    simp [BitVec.ofNat_add,BitVec.add_assoc]
  have zero : (BitVec.ofNat 64 n.val = 0#64) ↔ n.val = 0 := by clear count dec; revert n; decide +kernel
  have eq : runOps countControl s = {s.put 21 (BitVec.ofNat 64 n.val) with
      pc := s.pc + if n.val = 0 then 0x3a6#64 else 8#64} := by
    simp (config := {decide := true}) [countControl,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,count,dec,zero]
    split <;> simp [*]
  rw [eq]
  refine ⟨⟨rfl,?_,?_⟩,?_,?_,rfl⟩
  all_goals try
    intro r lo hi a b
    have h21 : 21 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [CPU.reg,CPU.put, *]

theorem header_public (seed : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (if seed then seedControl else retryControl) s =
      observations (if seed then seedControl else retryControl) t := by
  cases seed
  all_goals
    simp (config := {decide := true}) [seedControl,retryControl,observations,scalar,Op.accesses,Op.step,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

theorem count_public {s t : CPU} (pc : s.pc = t.pc) :
    observations countControl s = observations countControl t := by
  simp (config := {decide := true}) [countControl,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

/-- RISC-V also loops over the first seed. After decrement, 17 requests the
    second seed, 16 initializes the saved signature, and 1 through 15 draw again. -/
def seedPath (n : Nat) :=
  if n < 16 then testSeed else
  if n = 16 then testSeed ++ testFirst else (testSeed ++ testFirst) ++ secondSeed

structure Seeded (s t : CPU) (n : Nat) : Prop where
  frame : ControlFrame s t
  count : t.reg 21 = BitVec.ofNat 64 n
  winner : t.reg 20 = s.reg 20
  sep : n = 17 → t.reg 6 = 1
  size : n = 17 → t.reg 5 = 97
  pc : t.pc = s.pc + if n < 16 then 36#64 else if n = 16 then 20#64 else -88#64

theorem seed_effect (s : CPU) (n : Fin 18) (count : s.reg 21 = BitVec.ofNat 64 n.val) :
    Seeded s (runOps (seedPath n.val) s) n.val := by
  change s.regs[21] = BitVec.ofNat 64 n.val at count
  have low : (BitVec.ofNat 64 n.val).ult 16#64 = decide (n.val < 16) := by clear count; revert n; decide +kernel
  by_cases lt : n.val < 16
  · have no : n.val ≠ 17 := by omega
    rw [seedPath,if_pos lt]
    refine ⟨⟨?_,?_,?_⟩,?_,?_,fun e => (no e).elim,fun e => (no e).elim,?_⟩
    all_goals try
      intro r l h _ _
      have ne : 5 ≠ r.toNat := by bv_omega
    all_goals simp (config := {decide := true}) [testSeed,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc, *]
  · have split : n.val = 16 ∨ n.val = 17 := by have := n.isLt; omega
    rcases split with h | h <;> rw [h] at count ⊢
    all_goals refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
    all_goals try
      intro r l u _ _
      have ne : 5 ≠ r.toNat := by bv_omega
      have ne' : 6 ≠ r.toNat := by bv_omega
    all_goals simp (config := {decide := true}) [seedPath,testSeed,testFirst,secondSeed,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc, *]

theorem seed_public {s t : CPU} (n : Nat) (pc : s.pc = t.pc) (count : s.reg 21 = t.reg 21) :
    observations (seedPath n) s = observations (seedPath n) t := by
  change s.regs[21] = t.regs[21] at count
  unfold seedPath
  split
  · exact (show observations testSeed s = observations testSeed t from by
      simp (config := {decide := true}) [testSeed,observations,scalar,Op.accesses,Op.step,
        Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
        Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
        Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc])
  split
  all_goals
    simp (config := {decide := true}) [testSeed,testFirst,secondSeed,Crypto.RISCV64.Branch.taken,observations,scalar,Op.accesses,Op.step,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,count]
  all_goals split <;> simp [*]
  all_goals split <;> rfl

end Crypto.Secp256k1.Sign.RISCV64
