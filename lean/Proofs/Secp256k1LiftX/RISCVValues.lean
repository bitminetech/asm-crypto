import Proofs.Secp256k1LiftX.RISCVEngine
import Proofs.Secp256k1LiftX.CallValues

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

theorem Invocation.prepared {base : BitVec 64} {s : CPU} (c : Invocation base s) {u v : CPU} {i : CallIndex}
    (e : Engine base s u (before (keyX s) i)) (entry : EnteredCall i base u v) :
    (storage base s).Prepared v.mem (keyX s) i := by
  apply Storage.prepare c.storage_valid (c.constants e) _ e.holds
  intro p _
  rw [entry.memory]

structure Values (v : CPU) (x : Nat) (i : CallIndex) : Prop where
  modulus : (readLimbs v.mem (v.reg 12)).value = prime
  inverse : (v.mem.read64 (v.reg 12 + 32#64)).toNat = inverseWord.toNat
  unit : (readLimbs v.mem (v.reg 12 + 40#64)).value = montgomery 1
  leftWord : (readLimbs v.mem (v.reg 10)).value = left x i
  rightWord : (readLimbs v.mem (v.reg 11)).value = right x i
  leftBound : left x i < prime
  rightBound : right x i < prime

theorem Addresses.values {base : BitVec 64} {s v : CPU} {i : CallIndex} {x : Nat}
    (addrs : Addresses base s v i) (prepared : (storage base s).Prepared v.mem x i) :
    Values v x i := by
  have h := prepared.constants
  constructor
  · rw [addrs.table]; exact h.modulus
  · rw [addrs.table]; exact h.inverse
  · rw [addrs.table]; exact h.unit
  · rw [addrs.left]; exact prepared.leftWord
  · rw [addrs.right]; exact prepared.rightWord
  · exact prepared.leftBound
  · exact prepared.rightBound

end Crypto.Secp256k1.LiftX.RISCV64
