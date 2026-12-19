import Proofs.Secp256k1Sign.RISCVDrawing
import Proofs.Secp256k1Sign.RISCVStore
import Proofs.Secp256k1Sign.Stored
import Proofs.Secp256k1Sign.Pick

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.Secp256k1.PublicKey (orderWords valid)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

def nonceValue (s : CPU) := digestValue (digestAt s.mem (s.reg 2 + 88#64))

structure Drawn (s t : CPU) : Prop where
  value : (scalarWords t).value = (operand (nonceValue s)).val
  memory : t.mem = s.mem
  flag : t.reg 22 = bit64 (valid (nonceValue s))
  pc : t.pc = s.pc + 412#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

attribute [local irreducible] runOps

theorem draw_effect (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    Drawn s (runOps drawCode s) := by
  have input := read_input .nonce s
  have n : wordsAt (runOps (loadInput .nonce) s) ((runOps (loadInput .nonce) s).reg 25) = orderWords := by
    rw [input.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa only [wordsAt,input.memory] using table
  have pick := nonce_effect _ n
  rw [drawCode,run_append]
  refine ⟨?_,pick.memory.trans input.memory,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pick.words,safeWords_value,input_value];rfl
  · rw [pick.flag,input_value]
    change Crypto.P256.ModAdd.RISCV64.flagWord (valid (nonceValue s)) = _
    cases valid (nonceValue s) <;> rfl
  · rw [pick.pc,input.pc,BitVec.add_assoc];rfl
  all_goals simp only [pick.r2,pick.r19,pick.r20,pick.r21,pick.r25] <;> exact input.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)

structure CandidateReady (s t : CPU) : Prop where
  stored : Stored s.mem t.mem (s.reg 2 + 488#64) (operand (nonceValue s)).val
  flag : t.reg 22 = bit64 (valid (nonceValue s))
  pc : t.pc = s.pc + 422#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  winner : t.reg 20 = s.reg 20
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

def stageCode := drawCode ++ storeWords 488 2 4

theorem stage_effect (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    CandidateReady s (runOps stageCode s) := by
  have h₁ := draw_effect s table
  have h₂ := store_effect 488 2 4 (runOps drawCode s)
  rw [stageCode,run_append]
  have reg (r : Reg) : (runOps (storeWords 488 2 4) (runOps drawCode s)).reg r = (runOps drawCode s).reg r := by
    simp only [CPU.reg,h₂.saved]
  constructor
  · have store := store_limbs h₂.memory
    rw [h₁.value,h₁.memory,h₁.stack] at store
    exact store
  · rw [reg]; exact h₁.flag
  · rw [h₂.pc,h₁.pc,BitVec.add_assoc];rfl
  · rw [reg]; exact h₁.stack
  · rw [reg]; exact h₁.output
  · rw [reg]; exact h₁.winner
  · rw [reg]; exact h₁.counter
  · rw [reg]; exact h₁.pool

end Crypto.Secp256k1.Sign.RISCV64
