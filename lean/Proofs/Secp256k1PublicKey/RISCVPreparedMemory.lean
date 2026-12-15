import Proofs.Secp256k1PublicKey.RISCVPrepareMul

namespace Crypto.Secp256k1.PublicKey.RISCV64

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

theorem scalar_address {base : Addr} {s : CPU} (c : Invocation base s) :
    (tested s).reg 2#5 = (regionSlice (frame s) 992 32).base :=
  by
    have address := local_base ((native_gate c).stack.trans (enter_native s).sp) 0
    rw [BitVec.add_zero] at address
    exact address.symm

theorem generator_table_same {base : Addr} {s : CPU} (c : Invocation base s)
    (p : Addr) (inside : (constants base).Contains p) : (generatorLocated s).mem.cells p = s.mem.cells p := by
  have srcGen : (generatorLocated s).mem = (scalarSaved s).mem := (located (scalarSaved s) (-0x3bc#64)).memory
  have scalarFit : 992 + 8 * 4 ≤ (frame s).bytes := by change 1024 ≤ 1392; decide
  have apart : ¬(frame s).Contains p := fun near => c.frameTable p ⟨near, inside⟩
  rw [srcGen, show (scalarSaved s).mem = _ from (scalar_stored (tested s)).memory, scalar_address c,
    write_slice_outside _ _ c.memoryRead.valid 992 4 scalarFit _ p
      (fun hit => apart (regionSlice_inside _ _ _ c.memoryRead.valid scalarFit p hit)),
    (native_gate c).memory, (enter_native s).mem]
  exact saved_outside c p apart

theorem setup_memory {base : Addr} {s : CPU} (c : Invocation base s)
    (yes : valid (inputValue s) = true) (p : Addr)
    (apartUnit : ¬(regionSlice (frame s) 1088 32).Contains p)
    (apartGen : ¬(regionSlice (frame s) 1024 64).Contains p)
    (apartScalar : ¬(regionSlice (frame s) 992 32).Contains p) :
    (mulPrepared s).mem.cells p = (saved s).mem.cells p := by
  have const := (native_gate c).memory.trans (enter_native s).mem
  have g := generator_ready c yes
  have u := unit_ready c yes
  have srcUnit : (unitLocated s).mem = (generatorCopied s).mem := (located (generatorCopied s) (-0x4c4#64)).memory
  have srcGen : (generatorLocated s).mem = (scalarSaved s).mem := (located (scalarSaved s) (-0x3bc#64)).memory
  obtain ⟨_, dg⟩ := generator_ranges c yes
  obtain ⟨_, du⟩ := unit_ranges c yes
  have unitFit : 1088 + 8 * 4 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  have genFit : 1024 + 8 * 8 ≤ (frame s).bytes := by change 1088 ≤ 1392; decide
  have scalarFit : 992 + 8 * 4 ≤ (frame s).bytes := by change 1024 ≤ 1392; decide
  rw [u.memory, du, srcUnit]
  rw [show (regionSlice (frame s) 1088 96).base = (regionSlice (frame s) 1088 (8 * 4)).base from rfl]
  rw [write_slice_outside _ _ c.memoryRead.valid 1088 4 unitFit _ p
    apartUnit]
  rw [g.memory, dg, srcGen]
  rw [show (regionSlice (frame s) 1024 96).base = (regionSlice (frame s) 1024 (8 * 8)).base from rfl]
  rw [write_slice_outside _ _ c.memoryRead.valid 1024 8 genFit _ p
    apartGen]
  rw [show (scalarSaved s).mem = _ from (scalar_stored (tested s)).memory, scalar_address c,
    write_slice_outside _ _ c.memoryRead.valid 992 4 scalarFit _ p
      apartScalar, const]

theorem setup_outside {base : Addr} {s : CPU} (c : Invocation base s)
    (yes : valid (inputValue s) = true) (p : Addr) (apart : ¬(frame s).Contains p) :
    (mulPrepared s).mem.cells p = s.mem.cells p :=
  (setup_memory c yes p
    (fun hit => apart (regionSlice_inside _ _ _ c.memoryRead.valid (by change 1120 ≤ 1392; decide) _ hit))
    (fun hit => apart (regionSlice_inside _ _ _ c.memoryRead.valid (by change 1088 ≤ 1392; decide) _ hit))
    (fun hit => apart (regionSlice_inside _ _ _ c.memoryRead.valid (by change 1024 ≤ 1392; decide) _ hit))).trans
    (saved_outside c p apart)

theorem spills_disjoint {base : Addr} {s : CPU} (c : Invocation base s) (off bytes : Nat)
    (fits : off + bytes ≤ 1280) :
    (regionSlice (frame s) off bytes).Disjoint (PointMul.RISCV64.saved s) := by
  rw [saved_slice]
  exact regionSlices_disjoint _ _ _ _ _ c.memoryRead.valid fits (by change 1384 ≤ 1392; decide)

theorem setup_spills {base : Addr} {s : CPU} (c : Invocation base s)
    (yes : valid (inputValue s) = true) (p : Addr) (spill : (PointMul.RISCV64.saved s).Contains p) :
    (mulPrepared s).mem.cells p = (saved s).mem.cells p :=
  setup_memory c yes p
    (fun near => spills_disjoint c 1088 32 (by decide) p ⟨near, spill⟩)
    (fun near => spills_disjoint c 1024 64 (by decide) p ⟨near, spill⟩)
    (fun near => spills_disjoint c 992 32 (by decide) p ⟨near, spill⟩)

theorem setup_table_same {base : Addr} {s : CPU} (c : Invocation base s) (yes : valid (inputValue s) = true)
    (p : Addr) (atTable : (constants base).Contains p) : (mulPrepared s).mem.cells p = s.mem.cells p :=
  setup_outside c yes p (fun atFrame => c.frameTable p ⟨atFrame, atTable⟩)

theorem prepared_scalar {base : Addr} {s : CPU} (c : Invocation base s)
    (yes : valid (inputValue s) = true) :
    (readLimbs (mulPrepared s).mem (mulPrepared s).regs[2]).value = inputValue s := by
  let scalarRegion := regionSlice (frame s) 992 32
  have scalarFit : 992 + 32 ≤ (frame s).bytes := by change 1024 ≤ 1392; decide
  have genFit : 1024 + 64 ≤ (frame s).bytes := by change 1088 ≤ 1392; decide
  have unitFit : 1088 + 32 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  have scalarApartGen := regionSlices_disjoint (frame s) 992 32 1024 64 c.memoryRead.valid (by decide) genFit
  have scalarApartUnit := regionSlices_disjoint (frame s) 992 32 1088 32 c.memoryRead.valid (by decide) unitFit
  have scalarSame (p : Addr) (inside : scalarRegion.Contains p) :
      (mulPrepared s).mem.cells p = (scalarSaved s).mem.cells p := by
    have u := unit_ready c yes
    have g := generator_ready c yes
    have uMemory : (unitLocated s).mem = (generatorCopied s).mem := (located (generatorCopied s) (-0x4c4#64)).memory
    have gMemory : (generatorLocated s).mem = (scalarSaved s).mem := (located (scalarSaved s) (-0x3bc#64)).memory
    obtain ⟨_, du⟩ := unit_ranges c yes
    obtain ⟨_, dg⟩ := generator_ranges c yes
    rw [u.memory, du, uMemory]
    rw [show (regionSlice (frame s) 1088 96).base = (regionSlice (frame s) 1088 32).base from rfl]
    rw [write_slice_outside _ _ c.memoryRead.valid 1088 4 unitFit _ p (fun hit => scalarApartUnit p ⟨inside, hit⟩)]
    rw [g.memory, dg, gMemory]
    rw [show (regionSlice (frame s) 1024 96).base = (regionSlice (frame s) 1024 64).base from rfl]
    rw [write_slice_outside _ _ c.memoryRead.valid 1024 8 genFit _ p (fun hit => scalarApartGen p ⟨inside, hit⟩)]
  have scalarValid : scalarRegion.Valid := regionSlice_valid _ _ _ c.memoryRead.valid scalarFit
  have within : 0 + 32 ≤ scalarRegion.bytes := by change 32 ≤ 32; decide
  have wordSame := read_limbs_on scalarValid scalarSame 0 within
  change readLimbs (mulPrepared s).mem (scalarRegion.base + 0#64) =
    readLimbs (scalarSaved s).mem (scalarRegion.base + 0#64) at wordSame
  rw [BitVec.add_zero] at wordSame
  have stack : (mulPrepared s).regs[2] = scalarRegion.base :=
    ((prepared_stack c yes).trans ((native_gate c).stack.trans (enter_native s).sp).symm).trans (scalar_address c)
  rw [stack, wordSame]
  have stored : (scalarSaved s).mem = writeWords (tested s).mem scalarRegion.base
      (fun i => (tested s).reg (BitVec.ofNat 5 (14 + i))) 4 := by
    exact (scalar_stored (tested s)).memory.trans (congrArg (fun b => writeWords (tested s).mem b (fun i => (tested s).reg (BitVec.ofNat 5 (14 + i))) 4) (scalar_address c))
  have each (i : Nat) (bound : i < 4) :
      (scalarSaved s).mem.read64 (scalarRegion.base + BitVec.ofNat 64 (8 * i)) =
        (tested s).reg (BitVec.ofNat 5 (14 + i)) := by
    rw [stored]
    exact writeWords_word _ _ _ _ _ bound (by decide)
  have first := each 0 (by decide)
  have second := each 1 (by decide)
  have third := each 2 (by decide)
  have fourth := each 3 (by decide)
  change (scalarSaved s).mem.read64 (scalarRegion.base + 0#64) = (tested s).reg 14#5 at first
  change (scalarSaved s).mem.read64 (scalarRegion.base + 8#64) = (tested s).reg 15#5 at second
  change (scalarSaved s).mem.read64 (scalarRegion.base + 16#64) = (tested s).reg 16#5 at third
  change (scalarSaved s).mem.read64 (scalarRegion.base + 24#64) = (tested s).reg 17#5 at fourth
  rw [BitVec.add_zero] at first
  rw [readLimbs, first, second, third, fourth]
  exact (congrArg Crypto.P256.ModAdd.Words.value (native_gate c).words).trans (original_key c)

end Crypto.Secp256k1.PublicKey.RISCV64
