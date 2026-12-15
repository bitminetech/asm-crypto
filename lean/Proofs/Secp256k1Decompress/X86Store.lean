import Proofs.Secp256k1Decompress.X86Encode

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 480000

open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Base.ByteOrder (toBE)

def sourceOff (y : Bool) : Nat := if y then 128 else 96
def destOff (y : Bool) : Nat := if y then 32 else 0
def atStore (y : Bool) : Nat := if y then 116 else 56
def pastStore (y : Bool) : Nat := if y then 188 else 116
def written (s : Cpu) (y : Bool) := regionSlice (outputBuffer s) (destOff y) 32
def storeCode (y : Bool) : List Instr := emitCoordinate (sourceOff y) (if y then 8 else 5) (destOff y)

def store (y : Bool) (u : Cpu) := execute (storeCode y) u
def storeTrace (y : Bool) (u : Cpu) := parentTrace (storeCode y) u

structure Positioned (base : BitVec 64) (s u : Cpu) (off : Nat) : Prop where
  pc : u.rip = base + BitVec.ofNat 64 off
  stack : u.regs.get .rsp = (localsArea s).base
  destination : u.regs.get .rbp = (outputBuffer s).base
  live : u.ms = none

def current (u : Cpu) (y : Bool) :=
  (readLimbs u.mem (u.regs.get .rsp + BitVec.ofNat 64 (sourceOff y))).value

structure Stored (base : BitVec 64) (s u t : Cpu) (y : Bool) : Prop where
  pos : Positioned base s t (pastStore y)
  outside : ∀ p, ¬(written s y).Contains p → (byteView t.mem).cells p = (byteView u.mem).cells p
  value : ∀ i : Fin 32, (byteView t.mem).read8 ((written s y).base + BitVec.ofNat 64 i.val) =
    ((toBE 32 (current u y)).get i).toBitVec

theorem Invocation.written_valid {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (y : Bool) : (written s y).Valid :=
  regionSlice_valid _ _ _ c.output.extent (by change destOff y + 32 ≤ 64; cases y <;> decide)

theorem Invocation.written_inside {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (y : Bool) :
    ∀ p, (written s y).Contains p → (outputBuffer s).Contains p :=
  regionSlice_inside _ _ _ c.output.extent (by change destOff y + 32 ≤ 64; cases y <;> decide)

open Crypto.Secp256k1.PublicKey.X86_64 (CoordinateEmitted coordinate_emitted coordinateOutput coordinate_memory_byte coordinate_memory_outside)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.PointLoad.X86_64 (view_cells limbs)

private theorem asByte (m : Mem) (p : Val) : (byteView m).read8 p = m.read p := by
  simp [byteView, Arm64.Memory.ofFn, Arm64.Memory.read8]

private theorem Invocation.with_load {base : BitVec 64} {a : Authority} {s u v w : Cpu} (c : Invocation base a s)
    (y : Bool) (p : Positioned base s u (atStore y))
    (load : CoordinateLoaded (sourceOff y) (if y then 8 else 5) u v)
    (result : CoordinateEmitted (destOff y) v w) : Stored base s u w y := by
  have address : v.regs.get .rbp + BitVec.ofNat 64 (destOff y) = (written s y).base := by
    rw [load.output,p.destination]; rfl
  have valid : (⟨v.regs.get .rbp + BitVec.ofNat 64 (destOff y),32⟩ : Region).Valid := by
    rw [address]; exact c.written_valid y
  refine ⟨⟨?_,result.stack.trans (load.stack.trans p.stack),result.output.trans (load.output.trans p.destination),
    result.live.trans (load.live.trans p.live)⟩,?_,?_⟩
  · rw [result.pc,load.pc,p.pc,BitVec.add_assoc,BitVec.add_assoc]
    cases y <;> rfl
  · intro addr away
    rw [result.memory,← load.memory]
    apply view_cells
    exact coordinate_memory_outside v _ addr valid (by rw [address]; exact away)
  · intro i
    rw [result.memory,← address,asByte]
    have h := coordinate_memory_byte v (destOff y) i
    rw [load.words] at h
    exact h

theorem Invocation.stored {base : BitVec 64} {a : Authority} {s u : Cpu} (c : Invocation base a s)
    (y : Bool) (p : Positioned base s u (atStore y)) : Stored base s u (store y u) y := by
  let len := if y then 8 else 5
  let v := execute (coordinateSource (sourceOff y) len) u
  have load : CoordinateLoaded (sourceOff y) len u v := coordinate_loaded _ _ _ p.live
  have result := coordinate_emitted v (destOff y) (load.live.trans p.live)
  unfold store storeCode emitCoordinate
  rw [execute_append]
  exact c.with_load y p load result

end Crypto.Secp256k1.Decompress.X86_64
