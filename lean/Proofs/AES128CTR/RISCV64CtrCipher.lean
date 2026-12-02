import Proofs.AES128CTR.RISCV64CtrBatch
import Proofs.AES128CTR.RISCV64EncryptLeaf

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Poly1305.RISCV64 (savedBase)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)

def ctrEncryptArgs : List Op := [scalar (.add 10 0 9) 2, scalar (.add 11 0 2) 2]
def ctrEncryptCall : Op := aesCall 0x7c#64
def ctrEncryptEntry (s : CPU) : CPU := ctrEncryptCall.step (runDecoded ctrEncryptArgs s)
def ctrEncryptBatch (s : CPU) : CPU := executeEncrypt4 (ctrEncryptEntry s)

theorem ctr_encrypt_code_bound :
    ((ctrXorInstructions.drop 112).take 3).mapM decodeChunk = some (ctrEncryptArgs ++ [ctrEncryptCall]) := by
  decide +kernel

theorem ctr_return_even (base : BitVec 64) (offset : Nat) (aligned : base.toNat % 2 = 0)
    (instruction : (ctrXorOffset + offset) % 2 = 0) : (ctrXorPC base offset).toNat % 2 = 0 := by
  rw [ctrXorPC, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem ctr_encrypt_args (s : CPU) :
    runDecoded ctrEncryptArgs s = ((s.advance 4).put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5) := by
  simp (config := {decide := true}) [ctrEncryptArgs, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]
  simp [Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from rfl]

theorem ctr_encrypt_entry_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x170) :
    ctrEncryptEntry s = {(((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5)).put 1#5 (ctrXorPC base 0x178)) with
      pc := encryptPC base 0} := by
  rw [ctrEncryptEntry, ctrEncryptCall, ctr_encrypt_args, aes_call_effect]
  have next : s.pc + 4#64 = ctrXorPC base 0x174 := by rw [pc]; exact ctr_pc_plus base 0x170 4
  have back : s.pc + 4#64 + 4#64 = ctrXorPC base 0x178 := by rw [next]; exact ctr_pc_plus base 0x174 4
  have target : s.pc + 4#64 + 0x7c#64 = encryptPC base 0 := by
    rw [next, ctrXorPC, encryptPC, BitVec.add_assoc]
    rfl
  simp only [Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, back, target]
  rfl

private theorem reg_with_pc (s : CPU) (pc : BitVec 64) (r : Reg) : ({s with pc := pc}).reg r = s.reg r := rfl

structure CtrEncryptResult (base : BitVec 64) (s out : CPU) : Prop where
  ciphertext : readPlanesAt out (s.reg 2#5) = encryptWords
    (fun r => readPlanesAt s (s.reg 9#5 + BitVec.ofNat 64 (64 * r.val))) (readPlanesAt s (s.reg 2#5))
  stack : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, 2 ≤ i.val → out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  bytes : ∀ p, 64 ≤ (p - s.reg 2#5).toNat → 432 ≤ (p - (s.reg 2#5 - 432#64)).toNat → out.mem.cells p = s.mem.cells p
  pc : out.pc = ctrXorPC base 0x178

attribute [local irreducible] ctrEncryptEntry executeEncrypt4

set_option maxRecDepth 8192 in
theorem ctr_encrypt_batch_effect (base : BitVec 64) (s : CPU) (pc : s.pc = ctrXorPC base 0x170)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4Access (ctrEncryptEntry s)) : CtrEncryptResult base s (ctrEncryptBatch s) := by
  let entry := ctrEncryptEntry s
  let args := (((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5)).put 1#5 (ctrXorPC base 0x178))
  have shape : entry = {args with pc := encryptPC base 0} := ctr_encrypt_entry_effect base s pc
  have reg (r : Reg) : entry.reg r = args.reg r := by rw [shape]; exact reg_with_pc args _ r
  have schedule : entry.reg 10#5 = s.reg 9#5 := by rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  have data : encrypt4Buffer entry = s.reg 2#5 := by
    unfold encrypt4Buffer
    rw [reg]
    simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  have stack : entry.reg 2#5 = s.reg 2#5 := by rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  have back : entry.reg 1#5 = ctrXorPC base 0x178 := by rw [reg]; simp (config := {decide := true}) [args, Crypto.RISCV64.reg_put]
  have even : (entry.reg 1#5).toNat % 2 = 0 := by rw [back]; exact ctr_return_even base _ aligned (by decide)
  have memory : entry.mem = s.mem := by rw [shape]; rfl
  have target : entry.pc = encryptPC base 0 := congrArg CPU.pc shape
  obtain ⟨value, returnPC, outSP, preserve, frame⟩ := encrypt4_leaf_effect base entry target aligned even access
  change CtrEncryptResult base s (executeEncrypt4 entry)
  refine ⟨?_, outSP.trans stack, ?_, ?_, returnPC.trans back⟩
  · unfold encrypt4Keys at value
    rw [data, schedule] at value
    have old : readPlanesAt entry = readPlanesAt s := by funext p i; unfold readPlanesAt; rw [memory]
    rw [old] at value
    exact value
  · intro i normal
    refine (preserve i).trans ?_
    rw [reg]
    fin_cases i <;> simp (config := {decide := true}) [frameSlot, args, Crypto.RISCV64.reg_put] at normal ⊢
  · intro p buffer outside
    have floor : savedBase entry - 320#64 = s.reg 2#5 - 432#64 := by
      rw [savedBase, stack]
      simp [BitVec.sub_sub]
    rw [← data] at buffer
    rw [← floor] at outside
    exact (frame p buffer outside).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) memory)

end Crypto.AES128CTR.RISCV64
