import Proofs.Secp256k1PointAdd.RISCVInvoke
import Proofs.Secp256k1ECDH.RISCVInvocation
import Proofs.Secp256k1PointMul.RISCVRestore

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PointMul.RISCV64 (restoreCode restore_effect)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

def inputValue (s : CPU) : Nat := digestValue (digestAt s.mem (s.reg 11#5))


open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64 (Access)
open Crypto.Secp256k1.PointAdd.RISCV64 (pointAt residues)

def initialKey (s : CPU) := LiftX.bytesAt s.mem (s.reg 10#5)

class Prefix (s : CPU) where
  state : CPU
  events : List (List Access)
  point : PointMul.Point

def entered (s : CPU) [Prefix s] := Prefix.state (s := s)
def prefixEvents (s : CPU) [Prefix s] := Prefix.events (s := s)
def peerPoint (s : CPU) [Prefix s] := Prefix.point (s := s)
def tested (s : CPU) [Prefix s] : CPU := execute gate (entered s)
def rejected (s : CPU) [Prefix s] : CPU := execute restoreCode (tested s)

structure Entered (s t : CPU) : Prop where
  key : (scalarWords t).value = inputValue s
  input : t.reg 9#5 = s.reg 11#5
  output : t.reg 18#5 = s.reg 12#5
  sp : t.reg 2#5 = s.reg 2#5 - 400#64
  pc : t.pc = s.pc + 342#64
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p
  spills : ∀ p, (PointMul.RISCV64.saved s).Contains p → t.mem.cells p = (saved s).mem.cells p
  savedWords : ∀ i : Fin 13, t.mem.read64 ((PointMul.RISCV64.saved s).base + BitVec.ofNat 64 (8 * i.val)) =
    s.reg (frameSlot i.val).register

structure Invocation (base : Addr) (s : CPU) [Prefix s] : Prop extends Initial base s where
  path : Replay (imagesAt base) s (prefixEvents s) (entered s)
  facts : Entered s (entered s)
  count : (prefixEvents s).length ≤ LiftX.RISCV64.stepBound + 160
  peer : basePoint (initialKey s) = some (peerPoint s)
  point : pointAt (entered s) ((frame s).base + 1024#64) = residues (peerPoint s)

theorem enter_native {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    Entered s (entered s) := c.facts

theorem entry_replay {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    Replay (imagesAt base) s (prefixEvents s) (entered s) := c.path

theorem saved_slice (s : CPU) : PointMul.RISCV64.saved s = regionSlice (frame s) 1280 104 := by
  unfold PointMul.RISCV64.saved Crypto.Poly1305.RISCV64.savedBase frame regionSlice stackRegion
  apply congrArg (fun address => (⟨address, 104⟩ : Region))
  bv_omega

theorem saved_outside {base : Addr} {s : CPU} (c : Initial base s)
    (p : Addr) (outside : ¬(frame s).Contains p) : (saved s).mem.cells p = s.mem.cells p := by
  have region := regionSlice_valid (frame s) 1280 104 c.memoryRead.valid (by change 1384 ≤ 1392; decide)
  have away : ¬(regionSlice (frame s) 1280 104).Contains p := fun hit =>
    outside (regionSlice_inside (frame s) 1280 104 c.memoryRead.valid (by change 1384 ≤ 1392; decide) p hit)
  have offset := caller_outside_delta _ region p away
  rw [← saved_slice] at offset
  rw [(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p offset

theorem original_key {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    (scalarWords (entered s)).value = inputValue s := c.facts.key

theorem native_gate {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    Tested (entered s) (tested s) := by
  apply test_scalar
  have proof := enter_native c
  have address : (entered s).pc + 0x266a#64 = (constants base).base + 104#64 := by
    rw [proof.pc, c.pc, BitVec.add_assoc]
    unfold constants
    bv_omega
  change readLimbs (entered s).mem ((entered s).pc + 0x266a#64) = orderWords
  rw [address]
  have held p (hit : (constants base).Contains p) : (entered s).mem.cells p = s.mem.cells p :=
    proof.outside p (fun near => c.frameTable p ⟨near, hit⟩)
  have stable := read_limbs_on c.tableRead.valid held 104 (by change 136 ≤ 400; decide)
  exact stable.trans c.orderLiteral

structure Rejected (s t : CPU) : Prop where
  status : t.reg 10#5 = 4#64
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p

theorem rejected_returns {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (invalid : valid (inputValue s) = false) :
    (tested s).pc = base + 748#64 ∧ Rejected s (rejected s) := by
  have prep := enter_native c
  have gate := native_gate c
  have savedWords (i : Fin 13) :
      (tested s).mem.read64 ((PointMul.RISCV64.saved s).base + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
    rw [gate.memory]
    exact prep.savedWords i
  have restored := restore_effect s (tested s) (gate.stack.trans prep.sp) c.returnAligned savedWords
  have status : (rejected s).reg 10#5 = (tested s).reg 10#5 :=
    keeps_register restoreCode (tested s) 10 (by decide +kernel)
  refine ⟨?_, status.trans gate.status, restored.returns, restored.stack, restored.saved, ?_⟩
  · rw [gate.pc, original_key c, invalid, prep.pc, c.pc, BitVec.add_assoc]
    rfl
  · intro p apart
    rw [show (rejected s).mem = (tested s).mem from restored.memory, gate.memory]
    exact prep.outside p apart

end Crypto.Secp256k1.ECDH.RISCV64
