import Proofs.BlsFastAggregateVerifyCached.Boundary

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.Table

open Crypto.Baseline (Address)


variable {t : Table} {m : Arm64.Memory} {keys : KeyTable} {c : Cache} {i : Nat}

theorem input_address (t : Table) (i : Nat) :
    (t.input i).base = t.keys + BitVec.ofNat 64 i * BitVec.ofNat 64 t.stride := by
  rw [input,Nat.mul_comm,BitVec.ofNat_mul]

theorem Encoding.key_addr (e : t.Encoding keys c m) (i : Nat) :
    t.keys + BitVec.ofNat 64 i * m.read64 (t.cache.base+8#64) = (t.input i).base := by
  rw [e.stride,input_address]

theorem Encoding.slot_addr (e : t.Encoding keys c m) (i : Nat) :
    t.cache.base + m.read64 (t.cache.base+16#64) + BitVec.ofNat 64 i * 152#64 = (t.slot i).base := by
  rw [e.offset,slot_address]

theorem Encoding.key_mul (e : t.Encoding keys c m) (i : Nat) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 i).toNat * (m.read64 (t.cache.base+8#64)).toNat) +
      t.keys = (t.input i).base := by
  rw [BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.add_comm]
  exact e.key_addr i

theorem Encoding.slot_mul (e : t.Encoding keys c m) (i : Nat) :
    BitVec.ofNat 64 ((BitVec.ofNat 64 i).toNat * 152) + m.read64 (t.cache.base+16#64) +
      t.cache.base = (t.slot i).base := by
  rw [BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.add_comm _ t.cache.base,
    BitVec.add_comm _ (m.read64 _),← BitVec.add_assoc]
  exact e.slot_addr i

#print axioms input_address
#print axioms Encoding.key_addr
#print axioms Encoding.slot_addr
#print axioms Encoding.key_mul
#print axioms Encoding.slot_mul

end Crypto.BlsFastAggregateVerifyCached.Table
