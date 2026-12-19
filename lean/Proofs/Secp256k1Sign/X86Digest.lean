import Proofs.Secp256k1Sign.X86ResidueReplay

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Secp256k1.PublicKey (order orderWords)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def digestCode := loadInput .hash ++ reduction

def hashed (s : Cpu) := digestValue (digestAt (byteView s.mem) (s.regs.get .rsi)) % order

theorem digest_bytes (os) : span os 38 20 = digestCode := by cases os <;> decide +kernel

structure DigestReady (s : Cpu) : Prop where
  live : s.ms = none
  table : modulusWordsAt s = orderWords

structure Digested (s t : Cpu) : Prop where
  value : (limbs t).value = hashed s
  pc : t.rip = s.rip + 70#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  key : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .r14 = s.regs.get .r14
  pool : t.regs.get .r15 = s.regs.get .r15

theorem hash_loaded {s} (h : DigestReady s) :
    let u := runOps (loadInput .hash) s
    modulusWordsAt u = orderWords := by
  have f := read_input .hash s h.live
  dsimp only
  unfold modulusWordsAt
  rw [f.memory,f.saved .r15 (by decide) (by decide) (by decide) (by decide)]
  exact h.table

attribute [local irreducible] runOps

theorem digest_effect {s : Cpu} (h : DigestReady s) : Digested s (runOps digestCode s) := by
  have val : (limbs (runOps digestCode s)).value = hashed s := by
    have v := decoded_hash .linux s h.live h.table
    rw [hash_bytes,(reduction_bytes _).1] at v
    exact v
  refine ⟨val,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    have f := read_input .hash s h.live
    have c := reduction_effect _ f.live (hash_loaded h)
    rw [digestCode,execute_append]
  · rw [c.pc,f.pc,BitVec.add_assoc];rfl
  · exact c.memory.trans f.memory
  · exact (c.regs .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (f.saved .rsp (by decide) (by decide) (by decide) (by decide))
  · exact c.live
  · exact (c.regs .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (f.saved .r12 (by decide) (by decide) (by decide) (by decide))
  · exact (c.regs .r14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (f.saved .r14 (by decide) (by decide) (by decide) (by decide))
  · exact (c.regs .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (f.saved .r15 (by decide) (by decide) (by decide) (by decide))

end Crypto.Secp256k1.Sign.X86_64
