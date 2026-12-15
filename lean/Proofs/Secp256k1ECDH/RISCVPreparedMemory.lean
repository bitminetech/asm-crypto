import Proofs.Secp256k1ECDH.RISCVPrepareMul

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination)

set_option maxRecDepth 17000
set_option maxHeartbeats 650000

theorem write_slice_outside (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (off n : Nat) (fits : off + 8 * n ≤ r.bytes) (word : Nat → Addr) (p : Addr)
    (apart : ¬(regionSlice r off (8 * n)).Contains p) :
    (writeWords m (regionSlice r off (8 * n)).base word n).cells p = m.cells p := by
  have validSlice := regionSlice_valid r off (8 * n) valid fits
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ validSlice p apart)

theorem scalar_address {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    (tested s).reg 2#5 = (regionSlice (frame s) 992 32).base :=
  by
    have address := local_base ((native_gate c).stack.trans (enter_native c).sp) 0
    rw [BitVec.add_zero] at address
    exact address.symm

theorem setup_memory {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (p : Addr) (away : ¬(regionSlice (frame s) 992 32).Contains p) :
    (mulPrepared s).mem.cells p = (entered s).mem.cells p := by
  rw [mulPrepared,(scalar_stored _).memory,scalar_address c,
    write_slice_outside _ _ c.memoryRead.valid 992 4 (by change 1024 ≤ 1392; decide) _ p away,
    (native_gate c).memory]

theorem setup_outside {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (_yes : valid (inputValue s) = true) (p : Addr) (apart : ¬(frame s).Contains p) :
    (mulPrepared s).mem.cells p = s.mem.cells p :=
  (setup_memory c p (fun hit => apart
    (regionSlice_inside _ _ _ c.memoryRead.valid (by change 1024 ≤ 1392; decide) p hit))).trans
    (c.facts.outside p apart)

theorem spills_disjoint {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (off bytes : Nat)
    (fits : off + bytes ≤ 1280) :
    (regionSlice (frame s) off bytes).Disjoint (PointMul.RISCV64.saved s) := by
  rw [saved_slice]
  exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid fits (by change 1384 ≤ 1392; decide)

theorem setup_spills {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (yes : valid (inputValue s) = true) (p : Addr) (spill : (PointMul.RISCV64.saved s).Contains p) :
    (mulPrepared s).mem.cells p = (saved s).mem.cells p :=
  (setup_memory c p (fun near => spills_disjoint c 992 32 (by decide) p ⟨near,spill⟩)).trans
    (c.facts.spills p spill)

theorem setup_table_same {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true)
    (p : Addr) (atTable : (constants base).Contains p) : (mulPrepared s).mem.cells p = s.mem.cells p :=
  setup_outside c yes p (fun atFrame => c.frameTable p ⟨atFrame, atTable⟩)

theorem prepared_scalar {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (yes : valid (inputValue s) = true) :
    (readLimbs (mulPrepared s).mem (mulPrepared s).regs[2]).value = inputValue s := by
  let scalarRegion := regionSlice (frame s) 992 32
  have stack : (mulPrepared s).regs[2] = scalarRegion.base :=
    ((prepared_stack c yes).trans ((native_gate c).stack.trans (enter_native c).sp).symm).trans (scalar_address c)
  rw [stack]
  have stored : (mulPrepared s).mem = writeWords (tested s).mem scalarRegion.base
      (fun i => (tested s).reg (BitVec.ofNat 5 (14 + i))) 4 := by
    exact (scalar_stored (tested s)).memory.trans (congrArg (fun b => writeWords (tested s).mem b (fun i => (tested s).reg (BitVec.ofNat 5 (14 + i))) 4) (scalar_address c))
  have each (i : Nat) (bound : i < 4) :
      (mulPrepared s).mem.read64 (scalarRegion.base + BitVec.ofNat 64 (8 * i)) =
        (tested s).reg (BitVec.ofNat 5 (14 + i)) := by
    rw [stored]
    exact writeWords_word _ _ _ _ _ bound (by decide)
  have first := each 0 (by decide)
  have second := each 1 (by decide)
  have third := each 2 (by decide)
  have fourth := each 3 (by decide)
  change (mulPrepared s).mem.read64 (scalarRegion.base + 0#64) = (tested s).reg 14#5 at first
  change (mulPrepared s).mem.read64 (scalarRegion.base + 8#64) = (tested s).reg 15#5 at second
  change (mulPrepared s).mem.read64 (scalarRegion.base + 16#64) = (tested s).reg 16#5 at third
  change (mulPrepared s).mem.read64 (scalarRegion.base + 24#64) = (tested s).reg 17#5 at fourth
  rw [BitVec.add_zero] at first
  rw [readLimbs, first, second, third, fourth]
  exact (congrArg Crypto.P256.ModAdd.Words.value (native_gate c).words).trans (original_key c)

end Crypto.Secp256k1.ECDH.RISCV64
