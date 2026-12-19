import Proofs.Secp256k1Sign.ARMResidueReplay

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

def digestCode := loadInput .hash ++ reduction

def hashed (s : State) := digestValue (digestAt s.mem (s.readReg64 .x20)) % order

theorem digest_bytes (os) : span os 34 16 = digestCode := by cases os <;> decide +kernel

structure DigestReady (s : State) : Prop where
  order : Ready s
  read : Reads s.mem (s.readReg64 .x20)

structure Digested (s t : State) : Prop where
  value : (limbs t).value = hashed s
  pc : t.pc = s.pc + 64#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = .Running
  key : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x21 = s.readReg64 .x21
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

private theorem hash_saved (s : State) (i : BitVec 5) (low : 18#5 ≤ i) :
    (loaded .hash s).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have a : i ≠ 9#5 := by bv_omega
  have b : i ≠ 10#5 := by bv_omega
  have c : i ≠ 11#5 := by bv_omega
  have d : i ≠ 12#5 := by bv_omega
  simp [loaded,State.readReg64,State.writeReg64,State.setPC,RegFile.read,RegFile.write,
    a,b,c,d]

theorem hash_loaded {s} (h : DigestReady s) : Ready (loaded .hash s) :=
  ⟨h.order.live,by rw [loaded_order];exact h.order.readable,by rw [loaded_order];exact h.order.table⟩

attribute [local irreducible] runDecoded

theorem digest_effect {s : State} (h : DigestReady s) : Digested s (runDecoded digestCode s) := by
  have val : (limbs (runDecoded digestCode s)).value = hashed s := by
    have v := decoded_hash .linux s h.order h.read
    rw [hash_bytes,(reduction_bytes _).1] at v
    exact v
  refine ⟨val,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    have c := (reduction_effect _ (hash_loaded h)).2
    rw [digestCode,run_append,load_effect .hash s h.read]
  · rw [c.pc];change s.pc + 24#64 + 40#64 = _;rw [BitVec.add_assoc];rfl
  · exact c.memory
  · exact c.stack
  · exact c.live.trans h.order.live
  · exact (c.saved 19 (by decide) (by decide)).trans (hash_saved s 19 (by decide))
  · exact (c.saved 21 (by decide) (by decide)).trans (hash_saved s 21 (by decide))
  · exact (c.saved 26 (by decide) (by decide)).trans (hash_saved s 26 (by decide))
  · exact (c.saved 18 (by decide) (by decide)).trans (hash_saved s 18 (by decide))

end Crypto.Secp256k1.Sign.ARM64
