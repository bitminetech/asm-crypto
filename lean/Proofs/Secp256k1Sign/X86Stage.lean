import Proofs.Secp256k1Sign.X86Drawing
import Proofs.Secp256k1Sign.X86Store
import Proofs.Secp256k1Sign.Stored
import Proofs.Secp256k1Sign.Pick

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.Secp256k1.PublicKey (orderWords valid)
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

def nonceValue (s : Cpu) := digestValue (digestAt (byteView s.mem) (s.regs.get .rsp + 88#64))

structure Drawn (s t : Cpu) : Prop where
  value : (limbs t).value = (operand (nonceValue s)).val
  memory : t.mem = s.mem
  flag : t.regs.get .rbp = bit64 (valid (nonceValue s))
  pc : t.rip = s.rip + 105#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  output : t.regs.get .r14 = s.regs.get .r14
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15

attribute [local irreducible] runOps

theorem draw_effect (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    Drawn s (runOps drawCode s) := by
  have input := read_input .nonce s live
  have pick := nonce_effect _ input.live (input.table.trans table)
  have value : (limbs (runOps (loadInput .nonce) s)).value = nonceValue s := by
    rw [input.words,digest_words_value]; rfl
  rw [drawCode,execute_append]
  refine ⟨?_,pick.memory.trans input.memory,?_,?_,?_,pick.live,?_,?_,?_,?_⟩
  · rw [pick.words,safeWords_value,value]
  · rw [pick.flag,value]; rfl
  · rw [pick.pc,input.pc,BitVec.add_assoc];rfl
  all_goals exact (pick.regs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans (input.saved _ (by decide) (by decide) (by decide) (by decide))

structure CandidateReady (s t : Cpu) : Prop where
  stored : Stored (byteView s.mem) (byteView t.mem) (s.regs.get .rsp + 488#64) (operand (nonceValue s)).val
  flag : t.regs.get .rbp = bit64 (valid (nonceValue s))
  pc : t.rip = s.rip + 137#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  output : t.regs.get .r14 = s.regs.get .r14
  winner : t.regs.get .r12 = s.regs.get .r12
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15

def stageCode := drawCode ++ storeWords 488

theorem stage_effect (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    CandidateReady s (runOps stageCode s) := by
  have h₁ := draw_effect s live table
  have h₂ := store_effect 488 (runOps drawCode s) h₁.live
  rw [stageCode,execute_append]
  constructor
  · have store := store_limbs h₂.memory
    rw [h₁.value,h₁.memory,h₁.stack] at store
    exact store
  · rw [h₂.saved];exact h₁.flag
  · rw [h₂.pc,h₁.pc,BitVec.add_assoc];rfl
  · rw [h₂.saved];exact h₁.stack
  · exact h₂.live
  all_goals rw [h₂.saved]
  · exact h₁.output
  · exact h₁.winner
  · exact h₁.counter
  · exact h₁.pool

end Crypto.Secp256k1.Sign.X86_64
