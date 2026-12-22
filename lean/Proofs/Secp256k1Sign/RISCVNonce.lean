import Proofs.Secp256k1Sign.RISCVGate

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.Secp256k1.PublicKey (valid orderWords)
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations observations_append DataGrants dataGrants_append)
open Crypto.P256.ModAdd.RISCV64 (flagWord)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def mask : List Op :=
  [scalar (.and 22 5 6) 4, .core (.core (.core (.core (.sub 5 0 22)))),
   scalar (.and 14 14 5) 4, scalar (.and 15 15 5) 4, scalar (.and 16 16 5) 4,
   scalar (.and 17 17 5) 4, .core (.xorImmediate 6 22 1), scalar (.or 14 14 6) 4]

def nonce := check ++ mask

theorem nonce_bytes : span 557 29 = nonce := by decide +kernel

structure Masked (s t : CPU) (b : Bool) : Prop where
  words : scalarWords t = if b then scalarWords s else ⟨1,0,0,0⟩
  flag : t.reg 22 = flagWord b
  pc : t.pc = s.pc + 32#64
  memory : t.mem = s.mem
  r2 : t.reg 2 = s.reg 2
  r9 : t.reg 9 = s.reg 9
  r18 : t.reg 18 = s.reg 18
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r21 : t.reg 21 = s.reg 21
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem mask_effect (s : CPU) (b : Bool) (chosen : s.reg 5 &&& s.reg 6 = flagWord b) :
    Masked s (execute mask s) b := by
  change s.regs[5] &&& s.regs[6] = flagWord b at chosen
  cases b <;> constructor
  all_goals
    simp (config := {decide := true}) [mask, execute, scalar, Crypto.Poly1305.RISCV64.scalar,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, scalarWords, chosen,
      flagWord, BitVec.add_assoc]
  all_goals
    have allOnes (x : Addr) : x &&& 18446744073709551615#64 = x := by bv_kernel
    simp [allOnes]

structure Selected (s t : CPU) : Prop where
  words : scalarWords t = safeWords (scalarWords s)
  flag : t.reg 22 = flagWord (valid (scalarWords s).value)
  pc : t.pc = s.pc + 116#64
  memory : t.mem = s.mem
  r2 : t.reg 2 = s.reg 2
  r9 : t.reg 9 = s.reg 9
  r18 : t.reg 18 = s.reg 18
  r19 : t.reg 19 = s.reg 19
  r20 : t.reg 20 = s.reg 20
  r21 : t.reg 21 = s.reg 21
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem nonce_effect (s : CPU) (modulus : wordsAt s (s.reg 25) = orderWords) :
    Selected s (execute nonce s) := by
  have cmp := compare_effect s
  have nz := prepare_effect (execute compareGate s)
  have last := mask_effect (execute check s) _ (check_valid s modulus)
  simp only [nonce, check, execute, List.foldl_append] at *
  constructor
  · rw [last.words, nz.words, cmp.words]; rfl
  · exact last.flag
  · rw [last.pc, nz.pc, cmp.pc]; simp [BitVec.add_assoc]
  · rw [last.memory, nz.memory, cmp.memory]
  · rw [last.r2, nz.r2, cmp.r2]
  · rw [last.r9, nz.r9, cmp.r9]
  · rw [last.r18, nz.r18, cmp.r18]
  · rw [last.r19, nz.r19, cmp.r19]
  · rw [last.r20, nz.r20, cmp.r20]
  · rw [last.r21, nz.r21, cmp.r21]
  · rw [last.r23, nz.r23, cmp.r23]
  · rw [last.r24, nz.r24, cmp.r24]
  · rw [last.r25, nz.r25, cmp.r25]
  · rw [last.r26, nz.r26, cmp.r26]
  · rw [last.r27, nz.r27, cmp.r27]

theorem mask_public {s t : CPU} (pc : s.pc = t.pc) :
    observations mask s = observations mask t := by
  simp (config := {decide := true}) [mask, observations, scalar, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations,
    Crypto.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, pc]

theorem nonce_public {s t : CPU} (pc : s.pc = t.pc) (base : s.reg 25 = t.reg 25) :
    observations nonce s = observations nonce t := by
  have mid : (execute check s).pc = (execute check t).pc := by
    simp only [check, execute, List.foldl_append]
    change (execute nonzeroGate (execute compareGate s)).pc =
      (execute nonzeroGate (execute compareGate t)).pc
    rw [(prepare_effect _).pc, (prepare_effect _).pc, (compare_effect _).pc, (compare_effect _).pc, pc]
  have both : observations check s = observations check t := by
    simp only [check, observations_append]
    have midPC : (execute compareGate s).pc = (execute compareGate t).pc := by
      rw [(compare_effect s).pc, (compare_effect t).pc, pc]
    rw [comparison_public pc base, prepare_public midPC]
  rw [nonce, observations_append, observations_append, both, mask_public mid]

theorem nonce_grants (s : CPU)
    (read0 : (Access.read (s.reg 25#5) .double).permitted s.mem = true)
    (read8 : (Access.read (s.reg 25#5 + 8#64) .double).permitted s.mem = true)
    (read16 : (Access.read (s.reg 25#5 + 16#64) .double).permitted s.mem = true)
    (read24 : (Access.read (s.reg 25#5 + 24#64) .double).permitted s.mem = true) :
    DataGrants nonce s := by
  have shared := ((dataGrants_append _ _ _).mp (gate_grants s read0 read8 read16 read24)).1
  exact (dataGrants_append _ _ _).mpr ⟨shared, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem decoded_operand (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    (scalarWords (execute (span 557 29) s)).value = (operand (scalarWords s).value).val := by
  rw [nonce_bytes, (nonce_effect s table).words, safeWords_value]

end Crypto.Secp256k1.Sign.RISCV64
