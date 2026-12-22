import Proofs.Secp256k1Sign.RISCVResidueReplay

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.Secp256k1.PublicKey (order orderWords)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def digestCode := loadInput .hash ++ reduction

def hashed (s : CPU) := digestValue (digestAt s.mem (s.reg 18)) % order

theorem digest_bytes : span 135 122 = digestCode := by decide +kernel

structure DigestReady (s : CPU) : Prop where
  table : wordsAt s (s.reg 25) = orderWords

structure Digested (s t : CPU) : Prop where
  value : (scalarWords t).value = hashed s
  pc : t.pc = s.pc + 430#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  key : t.reg 9 = s.reg 9
  output : t.reg 19 = s.reg 19
  pool : t.reg 25 = s.reg 25

theorem hash_loaded {s} (h : DigestReady s) :
    let u := runOps (loadInput .hash) s
    wordsAt u (u.reg 25) = orderWords := by
  have f := read_input .hash s
  dsimp only
  unfold wordsAt
  rw [f.memory,f.saved 25 (by decide) (by decide) (by decide) (by decide) (by decide)]
  exact h.table

attribute [local irreducible] runOps

theorem digest_effect {s : CPU} (h : DigestReady s) : Digested s (runOps digestCode s) := by
  have val : (scalarWords (runOps digestCode s)).value = hashed s := by
    have v := decoded_hash s h.table
    rw [hash_bytes,reduction_bytes.1] at v
    exact v
  refine ⟨val,?_,?_,?_,?_,?_,?_⟩
  all_goals
    have f := read_input .hash s
    have c := (reduction_effect _ (hash_loaded h)).2
    rw [digestCode,run_append]
  · rw [c.pc,f.pc,BitVec.add_assoc];rfl
  · exact c.memory.trans f.memory
  · exact c.stack.trans (f.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact c.r9.trans (f.saved 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact c.r19.trans (f.saved 19 (by decide) (by decide) (by decide) (by decide) (by decide))
  · exact c.r25.trans (f.saved 25 (by decide) (by decide) (by decide) (by decide) (by decide))

end Crypto.Secp256k1.Sign.RISCV64
