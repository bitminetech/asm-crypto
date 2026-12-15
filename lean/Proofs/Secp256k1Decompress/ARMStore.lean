import Proofs.Secp256k1Decompress.ARMEncode

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Base.ByteOrder (toBE)
open Arm64 (Instr)
open Crypto.Secp256k1.PublicKey.ARM64 (emitCoordinate)

def sourceOff (y : Bool) : Nat := if y then 128 else 96
def destOff (y : Bool) : Nat := if y then 32 else 0
def atStore (y : Bool) : Nat := if y then 104 else 68
def pastStore (y : Bool) : Nat := if y then 144 else 104
def written (s : State) (y : Bool) := regionSlice (outputBuffer s) (destOff y) 32
def storeCode (y : Bool) : List Instr := if y then emitCoordinate 128 32 else emitFirst

def store (y : Bool) (u : State) := runDecoded (storeCode y) u
def storeTrace (y : Bool) (u : State) := Crypto.HMACSHA256.ARM64.decodedEvents (storeCode y) u

structure Positioned (base : BitVec 64) (s u : State) (off : Nat) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 off
  stack : u.sp = (localsArea s).base
  destination : u.readReg64 .x20 = (outputBuffer s).base
  live : u.status = .Running

def current (u : State) (y : Bool) :=
  (readLimbs u.mem (u.sp + BitVec.ofNat 64 (sourceOff y))).value

structure Stored (base : BitVec 64) (s u t : State) (y : Bool) : Prop where
  pos : Positioned base s t (pastStore y)
  outside : ∀ p, ¬(written s y).Contains p → t.mem.cells p = u.mem.cells p
  value : ∀ i : Fin 32, t.mem.read8 ((written s y).base + BitVec.ofNat 64 i.val) =
    ((toBE 32 (current u y)).get i).toBitVec

theorem Invocation.written_valid {base : BitVec 64} {s : State} (c : Invocation base s) (y : Bool) : (written s y).Valid :=
  regionSlice_valid _ _ _ c.output.valid (by change destOff y + 32 ≤ 64; cases y <;> decide)

theorem Invocation.written_inside {base : BitVec 64} {s : State} (c : Invocation base s) (y : Bool) :
    ∀ p, (written s y).Contains p → (outputBuffer s).Contains p :=
  regionSlice_inside _ _ _ c.output.valid (by change destOff y + 32 ≤ 64; cases y <;> decide)

open Crypto.Secp256k1.PublicKey.ARM64 (sourceAddress targetAddress coordinate_emitted emitted_coordinate_byte)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)

theorem Invocation.store_false {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (p : Positioned base s u (atStore false)) :
    Stored base s u (store false u) false := by
  have source : sourceAddress u 96 = (stackBuffer s).base + 576#64 := by
    unfold sourceAddress
    rw [p.stack]; unfold localsArea regionSlice
    rw [BitVec.add_assoc]; rfl
  have target : targetAddress u 0 = (written s false).base := by
    unfold targetAddress; rw [p.destination]; rfl
  have r : ReadBlock u.mem (sourceAddress u 96) := by
    rw [source]
    exact readable_block u.mem (stackBuffer s) 576 c.stackRead.valid
      (retains_readable path _ c.stackRead).read (by change 576 + 32 ≤ 736; decide)
  have w : WriteBlock u.mem (targetAddress u 0) := by
    rw [target]
    exact writable_block u.mem (outputBuffer s) 0 c.output.valid
      (retains_writable path _ c.output).write (by change 0 + 32 ≤ 64; decide)
  have result := first_emitted u r w
  change Stored base s u (runDecoded emitFirst u) false
  refine ⟨⟨?_,result.stack.trans p.stack,result.output.trans p.destination,result.live.trans p.live⟩,?_,?_⟩
  · rw [result.pc,p.pc,BitVec.add_assoc]; rfl
  · intro a away
    rw [result.memory,target]
    exact writeWords_outside _ _ _ 4 a (caller_outside_delta _ (c.written_valid false) a away)
  · intro i
    rw [← target]
    exact first_byte u r w i

theorem Invocation.store_true {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (p : Positioned base s u (atStore true)) :
    Stored base s u (store true u) true := by
  have source : sourceAddress u 128 = (stackBuffer s).base + 608#64 := by
    unfold sourceAddress
    rw [p.stack]; unfold localsArea regionSlice
    rw [BitVec.add_assoc]; rfl
  have target : targetAddress u 32 = (written s true).base := by
    unfold targetAddress; rw [p.destination]; rfl
  have r : ReadBlock u.mem (sourceAddress u 128) := by
    rw [source]
    exact readable_block u.mem (stackBuffer s) 608 c.stackRead.valid
      (retains_readable path _ c.stackRead).read (by change 608 + 32 ≤ 736; decide)
  have w : WriteBlock u.mem (targetAddress u 32) := by
    rw [target]
    exact writable_block u.mem (outputBuffer s) 32 c.output.valid
      (retains_writable path _ c.output).write (by change 32 + 32 ≤ 64; decide)
  have result := coordinate_emitted u 128 32 r w
  change Stored base s u (runDecoded (emitCoordinate 128 32) u) true
  refine ⟨⟨?_,result.stack.trans p.stack,result.output.trans p.destination,result.live.trans p.live⟩,?_,?_⟩
  · rw [result.pc,p.pc,BitVec.add_assoc]; rfl
  · intro a away
    rw [result.memory,target]
    exact writeWords_outside _ _ _ 4 a (caller_outside_delta _ (c.written_valid true) a away)
  · intro i
    rw [← target]
    exact emitted_coordinate_byte u 128 32 r w i

end Crypto.Secp256k1.Decompress.ARM64
