import Proofs.Secp256k1Decompress.RISCVEncode

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants dataGrants_append)
open Crypto.RISCV64 (Reg Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open EthLib.Base.ByteOrder (toBE)
open Crypto.Secp256k1.PublicKey.RISCV64 (loadCoordinate storeCoordinate coordinate_loaded coordinate_as_words)

def sourceOff (y : Bool) : Nat := if y then 128 else 96
def destOff (y : Bool) : Nat := if y then 32 else 0
def atStore (y : Bool) : Nat := if y then 316 else 52
def pastStore (y : Bool) : Nat := if y then 580 else 316
def written (s : CPU) (y : Bool) := regionSlice (outputBuffer s) (destOff y) 32
def storeCode (y : Bool) : List Op := emitCoordinate (BitVec.ofNat 64 (sourceOff y)) (BitVec.ofNat 64 (destOff y))

def store (y : Bool) (u : CPU) := execute (storeCode y) u
def storeTrace (y : Bool) (u : CPU) := observations (storeCode y) u

structure Positioned (base : BitVec 64) (s u : CPU) (off : Nat) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 off
  stack : u.reg 2 = (localsArea s).base
  destination : u.reg 18 = (outputBuffer s).base

def current (u : CPU) (y : Bool) :=
  (readLimbs u.mem (u.reg 2 + BitVec.ofNat 64 (sourceOff y))).value

structure Stored (base : BitVec 64) (s u t : CPU) (y : Bool) : Prop where
  pos : Positioned base s t (pastStore y)
  outside : ∀ p, ¬(written s y).Contains p → t.mem.cells p = u.mem.cells p
  value : ∀ i : Fin 32, t.mem.read8 ((written s y).base + BitVec.ofNat 64 i.val) =
    ((toBE 32 (current u y)).get i).toBitVec

theorem Invocation.written_valid {base : BitVec 64} {s : CPU} (c : Invocation base s) (y : Bool) : (written s y).Valid :=
  regionSlice_valid _ _ _ c.output.extent (by change destOff y + 32 ≤ 64; cases y <;> decide)

theorem Invocation.written_inside {base : BitVec 64} {s : CPU} (c : Invocation base s) (y : Bool) :
    ∀ p, (written s y).Contains p → (outputBuffer s).Contains p :=
  regionSlice_inside _ _ _ c.output.extent (by change destOff y + 32 ≤ 64; cases y <;> decide)

open Crypto.Secp256k1.PublicKey.RISCV64 (LoadedCoordinate emitWords emit_pc emit_keeps_register
  emitWords_outside store_coordinate_byte writeArea)

theorem Invocation.stored {base : Addr} {s u : CPU} (c : Invocation base s)
    (y : Bool) (p : Positioned base s u (atStore y)) : Stored base s u (store y u) y := by
  let src := BitVec.ofNat 64 (sourceOff y)
  let dst := BitVec.ofNat 64 (destOff y)
  let v := execute (loadCoordinate src) u
  have load : LoadedCoordinate src u v := coordinate_loaded u src
  have address : v.reg 18#5 + dst = (written s y).base := by rw [load.output]; have z : u.reg 18#5 = _ := p.destination; rw [z]; rfl
  have area : writeArea v dst [17,16,15,14] = written s y := by unfold writeArea; rw [address]; rfl
  have valid := c.written_valid y
  rw [← area] at valid
  have safe : ∀ r : Reg, r ∈ [17,16,15,14] → r ≠ 31#5 := by decide +kernel
  unfold store storeCode emitCoordinate
  rw [execute_append]
  change Stored base s u (execute (storeCoordinate dst) v) y
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [coordinate_as_words,emit_pc _ _ _ safe,load.pc,p.pc,BitVec.add_assoc,BitVec.add_assoc]
    cases y <;> rfl
  · rw [coordinate_as_words,emit_keeps_register _ _ _ _ (by decide)]; exact load.stack.trans p.stack
  · rw [coordinate_as_words,emit_keeps_register _ _ _ _ (by decide)]; exact load.output.trans p.destination
  · intro addr away
    rw [coordinate_as_words,emitWords_outside _ _ _ valid safe addr (by rw [area]; exact away),load.memory]
  · intro i
    rw [← address]
    have h := store_coordinate_byte v dst valid i
    rw [load.value] at h
    exact h

end Crypto.Secp256k1.Decompress.RISCV64
