import Proofs.Secp256k1Sign.SeedScalars
import Proofs.Secp256k1Sign.RISCVDigestReplay

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.Secp256k1.PublicKey (order orderWords)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def seedScalarSetup := (storeWords 424 2 2 ++ digestCode) ++ storeWords 456 2 2

structure ScalarsPrepared (s t : CPU) : Prop where
  slots : SeedScalars s.mem t.mem (s.reg 2) (scalarWords s).value (hashed s)
  words : (scalarWords t).value = hashed s
  pc : t.pc = s.pc + 446#64
  stack : t.reg 2 = s.reg 2
  key : t.reg 9 = s.reg 9
  output : t.reg 19 = s.reg 19
  pool : t.reg 25 = s.reg 25

attribute [local irreducible] runOps

theorem scalar_setup_effect {s : CPU}
    (h : DigestReady (runOps (storeWords 424 2 2) s))
    (apart : ∀ i : Fin 32, 32 ≤ (s.reg 18 + BitVec.ofNat 64 i.val -
      (s.reg 2 + 424#64)).toNat) : ScalarsPrepared s (runOps seedScalarSetup s) := by
  let u := runOps (storeWords 424 2 2) s
  let v := runOps digestCode u
  have d : Staged 424 2 2 s u := store_effect 424 2 2 s
  have z : Digested u v := digest_effect h
  have e := store_effect 456 2 2 v
  have placed : Stored s.mem u.mem (s.reg 2 + 424#64) (scalarWords s).value := store_limbs d.memory
  have ptr : u.reg 18 = s.reg 18 := by simp only [CPU.reg,d.saved]
  have eq : hashed u = hashed s := by unfold hashed;rw [ptr,placed.digest _ apart]
  have stk : v.reg 2 = s.reg 2 := z.stack.trans (by simp only [CPU.reg,d.saved])
  rw [seedScalarSetup,run_append,run_append]
  change ScalarsPrepared s (runOps (storeWords 456 2 2) v)
  have y := store_limbs e.memory
  rw [z.memory,stk,z.value,eq] at y
  constructor
  · exact seed_scalars placed y
  · rw [← eq,← z.value]
    simp only [scalarWords,CPU.reg,e.saved]
  · rw [e.pc,z.pc,d.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · simp only [CPU.reg,e.saved] at stk ⊢;exact stk
  · have g := z.key
    simp only [CPU.reg,e.saved,d.saved] at g ⊢;exact g
  · have g := z.output
    simp only [CPU.reg,e.saved,d.saved] at g ⊢;exact g
  · have g := z.pool
    simp only [CPU.reg,e.saved,d.saved] at g ⊢;exact g

end Crypto.Secp256k1.Sign.RISCV64
