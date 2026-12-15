import Proofs.Secp256k1LiftX.X86Engine
import Proofs.Secp256k1LiftX.CallValues

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.X86_64 (byteView_write64)

theorem Invocation.link_outside {base : BitVec 64} {a : Authority} {s u v : Cpu} {i : CallIndex}
    (c : Invocation base a s) (reg : Registers base s u) (entry : EnteredCall i base u v)
    (p : Val) (outside : ¬(nestedStack s).Contains p) :
    (byteView v.mem).cells p = (byteView u.mem).cells p := by
  have valid := c.stackRead.extent
  have ret : (returnSlot s).Valid :=
    regionSlice_valid _ 208 8 valid (by change 208 + 8 ≤ 464; decide)
  have address : (returnSlot s).base = u.regs.get .rsp - 8#64 := by
    rw [reg.stack,locals_base]
    unfold returnSlot stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide),BitVec.sub_sub]
    rfl
  have apart : ¬(returnSlot s).Contains p := by
    unfold returnSlot nestedStack regionSlice Region.Contains at *
    have fit : (stackBuffer s).base.toNat + 464 ≤ 2^64 := valid
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at *
    omega
  have gap := caller_outside_delta _ ret p apart
  rw [address] at gap
  rw [entry.memory,byteView_write64]
  exact write64_cells_outside _ _ _ _ gap

theorem Invocation.prepared {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v : Cpu} {i : CallIndex}
    (e : Engine base s u (before (keyX s) i)) (entry : EnteredCall i base u v) :
    (storage base s).Prepared (byteView v.mem) (keyX s) i := by
  apply Storage.prepare c.storage_valid (c.constants e) _ e.holds
  exact c.link_outside e.regs entry

structure Values (v : Cpu) (x : Nat) (i : CallIndex) : Prop where
  modulus : (readLimbs v.mem (v.regs.get .rdx)).value = prime
  inverse : (v.mem.readSize .q (v.regs.get .rdx + 32#64)).toNat = inverseWord.toNat
  unit : (readLimbs v.mem (v.regs.get .rdx + 40#64)).value = montgomery 1
  leftWord : (readLimbs v.mem (v.regs.get .rdi)).value = left x i
  rightWord : (readLimbs v.mem (v.regs.get .rsi)).value = right x i
  leftBound : left x i < prime
  rightBound : right x i < prime

theorem Addresses.values {base : BitVec 64} {s v : Cpu} {i : CallIndex} {x : Nat}
    (addrs : Addresses base s v i) (prepared : (storage base s).Prepared (byteView v.mem) x i) :
    Values v x i := by
  have h := prepared.constants
  constructor
  · rw [addrs.table,native_read_view]; exact h.modulus
  · rw [addrs.table,byteView_read64]; exact h.inverse
  · rw [addrs.table,native_read_view]; exact h.unit
  · rw [addrs.left,native_read_view]; exact prepared.leftWord
  · rw [addrs.right,native_read_view]; exact prepared.rightWord
  · exact prepared.leftBound
  · exact prepared.rightBound

end Crypto.Secp256k1.LiftX.X86_64
