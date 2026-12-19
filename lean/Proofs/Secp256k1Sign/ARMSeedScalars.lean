import Proofs.Secp256k1Sign.SeedScalars
import Proofs.Secp256k1Sign.ARMDigestReplay

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.Secp256k1.PublicKey (order orderWords)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads run_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def seedScalarSetup := (storeWords 424 ++ digestCode) ++ storeWords 456

structure ScalarsPrepared (s t : State) : Prop where
  slots : SeedScalars s.mem t.mem (s.sp) (limbs s).value (hashed s)
  words : (limbs t).value = hashed s
  pc : t.pc = s.pc + 88#64
  stack : t.sp = s.sp
  live : t.status = .Running
  key : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x21 = s.readReg64 .x21
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

attribute [local irreducible] runDecoded

theorem scalar_setup_effect {s : State}
    (write : WriteBlock s.mem (s.sp + 424#64))
    (last : WriteBlock (runDecoded (storeWords 424) s).mem (s.sp + 456#64))
    (h : DigestReady (runDecoded (storeWords 424) s))
    (apart : ∀ i : Fin 32, 32 ≤ (s.readReg64 .x20 + BitVec.ofNat 64 i.val -
      (s.sp + 424#64)).toNat) : ScalarsPrepared s (runDecoded seedScalarSetup s) := by
  let u := runDecoded (storeWords 424) s
  let v := runDecoded digestCode u
  have d : Staged 424 s u := store_effect 424 s write
  have z : Digested u v := digest_effect h
  have e := store_effect 456 v (by rw [z.stack,z.memory,d.stack];exact last)
  have placed : Stored s.mem u.mem (s.sp + 424#64) (limbs s).value := store_limbs d.memory
  have ptr : u.readReg64 .x20 = s.readReg64 .x20 := d.saved 20 (by decide)
  have eq : hashed u = hashed s := by unfold hashed;rw [ptr,placed.digest _ apart]
  have stk : v.sp = s.sp := z.stack.trans d.stack
  rw [seedScalarSetup,run_append,run_append]
  change ScalarsPrepared s (runDecoded (storeWords 456) v)
  have y := store_limbs e.memory
  rw [z.memory,stk,z.value,eq] at y
  constructor
  · exact seed_scalars placed y
  · rw [← eq,← z.value]
    have same (j : BitVec 5) (ne : j ≠ 15#5) := e.saved j ne
    unfold limbs
    rw [show (runDecoded (storeWords 456) v).readReg64 .x9 = v.readReg64 .x9 from same 9 (by decide),
      show (runDecoded (storeWords 456) v).readReg64 .x10 = v.readReg64 .x10 from same 10 (by decide),
      show (runDecoded (storeWords 456) v).readReg64 .x11 = v.readReg64 .x11 from same 11 (by decide),
      show (runDecoded (storeWords 456) v).readReg64 .x12 = v.readReg64 .x12 from same 12 (by decide)]
  · rw [e.pc,z.pc,d.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · exact e.stack.trans stk
  · exact e.live.trans z.live
  · exact (e.saved 19 (by decide)).trans (z.key.trans (d.saved 19 (by decide)))
  · exact (e.saved 21 (by decide)).trans (z.output.trans (d.saved 21 (by decide)))
  · exact (e.saved 26 (by decide)).trans (z.pool.trans (d.saved 26 (by decide)))
  · exact (e.saved 18 (by decide)).trans (z.platform.trans (d.saved 18 (by decide)))

end Crypto.Secp256k1.Sign.ARM64
