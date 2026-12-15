import Proofs.Secp256k1PublicKey.RISCVInvocation
import Proofs.Secp256k1PointMul.RISCVRestore

namespace Crypto.Secp256k1.PublicKey.RISCV64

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

def inputValue (s : CPU) : Nat := digestValue (digestAt s.mem (s.reg 10#5))

def tested (s : CPU) : CPU := execute gate (entered s)

def rejected (s : CPU) : CPU := execute restoreCode (tested s)

theorem saved_slice (s : CPU) : PointMul.RISCV64.saved s = regionSlice (frame s) 1280 104 := by
  unfold PointMul.RISCV64.saved Crypto.Poly1305.RISCV64.savedBase frame regionSlice stackRegion
  apply congrArg (fun address => (⟨address, 104⟩ : Region))
  bv_omega

theorem saved_outside {base : Addr} {s : CPU} (c : Invocation base s)
    (p : Addr) (outside : ¬(frame s).Contains p) : (saved s).mem.cells p = s.mem.cells p := by
  have region := regionSlice_valid (frame s) 1280 104 c.memoryRead.valid (by change 1384 ≤ 1392; decide)
  have away : ¬(regionSlice (frame s) 1280 104).Contains p := fun hit =>
    outside (regionSlice_inside (frame s) 1280 104 c.memoryRead.valid (by change 1384 ≤ 1392; decide) p hit)
  have offset := caller_outside_delta _ region p away
  rw [← saved_slice] at offset
  rw [(save_effect s).memory]
  exact writeWords_outside _ _ _ 13 p offset

theorem original_key {base : Addr} {s : CPU} (c : Invocation base s) :
    (scalarWords (entered s)).value = inputValue s := by
  rw [(enter_native s).key]
  unfold inputValue digestValue digestAt
  have same : octets (saved s).mem (s.reg 10#5) 32 = octets s.mem (s.reg 10#5) 32 := by
    unfold octets
    apply List.map_congr_left
    intro i hi
    have addr := caller_region_contains_offset (input s) c.inputRead.valid i (List.mem_range.mp hi)
    have stable := saved_outside c _
      (fun near => c.frameInput _ ⟨near, addr⟩)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ stable)
  change EthLib.Base.ByteOrder.ofBE (octets (saved s).mem (s.reg 10#5) 32) =
    EthLib.Base.ByteOrder.ofBE (octets s.mem (s.reg 10#5) 32)
  rw [same]

theorem native_gate {base : Addr} {s : CPU} (c : Invocation base s) :
    Tested (entered s) (tested s) := by
  apply test_scalar
  have proof := enter_native s
  have address : (entered s).pc + 0x2c48#64 = (constants base).base + 104#64 := by
    rw [proof.pc, c.pc, BitVec.add_assoc]
    unfold constants
    bv_omega
  change readLimbs (entered s).mem ((entered s).pc + 0x2c48#64) = orderWords
  rw [proof.mem, address]
  have held p (hit : (constants base).Contains p) : (saved s).mem.cells p = s.mem.cells p :=
    saved_outside c p (fun near => c.frameTable p ⟨near, hit⟩)
  have stable := read_limbs_on c.tableRead.valid held 104 (by change 136 ≤ 368; decide)
  exact stable.trans c.orderLiteral

structure Rejected (s t : CPU) : Prop where
  status : t.reg 10#5 = 4#64
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p

theorem rejected_returns {base : Addr} {s : CPU} (c : Invocation base s) (invalid : valid (inputValue s) = false) :
    (tested s).pc = base + 822#64 ∧ Rejected s (rejected s) := by
  have prep := enter_native s
  have gate := native_gate c
  have savedWords (i : Fin 13) :
      (tested s).mem.read64 ((PointMul.RISCV64.saved s).base + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
    rw [gate.memory, prep.mem, (save_effect s).memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have restored := restore_effect s (tested s) (gate.stack.trans prep.sp) c.returnAligned savedWords
  have status : (rejected s).reg 10#5 = (tested s).reg 10#5 :=
    keeps_register restoreCode (tested s) 10 (by decide +kernel)
  refine ⟨?_, status.trans gate.status, restored.returns, restored.stack, restored.saved, ?_⟩
  · rw [gate.pc, original_key c, invalid, prep.pc, c.pc, BitVec.add_assoc]
    rfl
  · intro p apart
    rw [show (rejected s).mem = (tested s).mem from restored.memory, gate.memory, prep.mem]
    exact saved_outside c p apart

end Crypto.Secp256k1.PublicKey.RISCV64
