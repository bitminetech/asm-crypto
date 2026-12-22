import Proofs.Secp256k1Sign.SeedScalars
import Proofs.Secp256k1Sign.X86DigestReplay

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

def seedScalarSetup := (storeWords 424 ++ digestCode) ++ storeWords 456

structure ScalarsPrepared (s t : Cpu) : Prop where
  slots : SeedScalars (byteView s.mem) (byteView t.mem) (s.regs.get .rsp) (limbs s).value (hashed s)
  words : (limbs t).value = hashed s
  pc : t.rip = s.rip + 134#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  key : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .r14 = s.regs.get .r14
  pool : t.regs.get .r15 = s.regs.get .r15

attribute [local irreducible] runOps

theorem scalar_setup_effect {s : Cpu}
    (live : s.ms = none)
    (h : DigestReady (runOps (storeWords 424) s))
    (apart : ∀ i : Fin 32, 32 ≤ (s.regs.get .rsi + BitVec.ofNat 64 i.val -
      (s.regs.get .rsp + 424#64)).toNat) : ScalarsPrepared s (runOps seedScalarSetup s) := by
  let u := runOps (storeWords 424) s
  let v := runOps digestCode u
  have d : Staged 424 s u := store_effect 424 s live
  have z : Digested u v := digest_effect h
  have e := store_effect 456 v z.live
  have placed : Stored (byteView s.mem) (byteView u.mem) (s.regs.get .rsp + 424#64) (limbs s).value := store_limbs d.memory
  have ptr : u.regs.get .rsi = s.regs.get .rsi := by rw [d.saved]
  have eq : hashed u = hashed s := by unfold hashed;rw [ptr,placed.digest _ apart]
  have stk : v.regs.get .rsp = s.regs.get .rsp := z.stack.trans (by rw [d.saved])
  rw [seedScalarSetup,execute_append,execute_append]
  change ScalarsPrepared s (runOps (storeWords 456) v)
  have y := store_limbs e.memory
  rw [z.memory,stk,z.value,eq] at y
  constructor
  · exact seed_scalars placed y
  · rw [← eq,← z.value]
    simp only [limbs,e.saved]
  · rw [e.pc,z.pc,d.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [e.saved,stk]
  · exact e.live
  · rw [e.saved,z.key,d.saved]
  · rw [e.saved,z.output,d.saved]
  · rw [e.saved,z.pool,d.saved]

end Crypto.Secp256k1.Sign.X86_64
