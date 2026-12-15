import Proofs.Secp256k1PublicKey.RISCVPreparedMemory
import Proofs.Secp256k1PointAdd.RISCVInvoke

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination Copied CopyLayout pointAt residues)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 17000
set_option maxHeartbeats 650000

private theorem copied_limbs {shape : CopyLayout} {a b : CPU} {count : Nat}
    (copy : Copied shape a b count) (index : Nat) (fits : index + 4 ≤ count)
    (finite : 8 * count < 2 ^ 64) :
    readLimbs b.mem ((destination shape a).base + BitVec.ofNat 64 (8 * index)) =
      readLimbs a.mem ((source shape a).base + BitVec.ofNat 64 (8 * index)) := by
  have word (j : Nat) (bound : j < 4) :
      b.mem.read64 ((destination shape a).base + BitVec.ofNat 64 (8 * index) + BitVec.ofNat 64 (8 * j)) =
        a.mem.read64 ((source shape a).base + BitVec.ofNat 64 (8 * index) + BitVec.ofNat 64 (8 * j)) := by
    rw [copy.memory, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    exact writeWords_word _ _ _ _ _ (by omega) finite
  have first := word 0 (by decide)
  have second := word 1 (by decide)
  have third := word 2 (by decide)
  have fourth := word 3 (by decide)
  change b.mem.read64 (_ + 0#64) = a.mem.read64 (_ + 0#64) at first
  rw [BitVec.add_zero, BitVec.add_zero] at first
  simp only [readLimbs, first, second, third, fourth]

private theorem generator_lit {base : Addr} {s : CPU} (c : Invocation base s) (yes : valid (inputValue s) = true)
    (off : Nat) (part : off = 0 ∨ off = 32) :
    readLimbs (mulPrepared s).mem ((frame s).base + BitVec.ofNat 64 (1024 + off)) =
      readLimbs s.mem ((constants base).base + BitVec.ofNat 64 (208 + off)) := by
  have fits : off + 32 ≤ 64 := by rcases part with rfl | rfl <;> decide
  have xyFit : 1024 + 64 ≤ (frame s).bytes := by change 1088 ≤ 1392; decide
  have unitFit : 1088 + 32 ≤ (frame s).bytes := by change 1120 ≤ 1392; decide
  have apart := regionSlices_disjoint (frame s) 1024 64 1088 32 c.memoryRead.valid (by decide) unitFit
  have u := unit_ready c yes
  obtain ⟨_, du⟩ := unit_ranges c yes
  have stable (p : Addr) (inside : (regionSlice (frame s) 1024 64).Contains p) :
      (mulPrepared s).mem.cells p = (generatorCopied s).mem.cells p := by
    rw [u.memory, du, show (unitLocated s).mem = (generatorCopied s).mem from (located _ (-0x4c4#64)).memory]
    rw [show (regionSlice (frame s) 1088 96).base = (regionSlice (frame s) 1088 32).base from rfl]
    rw [write_slice_outside _ _ c.memoryRead.valid 1088 4 unitFit _ p (fun hit => apart p ⟨inside, hit⟩)]
  have observed := read_limbs_on (regionSlice_valid _ _ _ c.memoryRead.valid xyFit) stable off fits
  unfold regionSlice at observed
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at observed
  rw [observed]
  have canRead:
      ∀ i : Nat, i = 0 ∨ i = 4 →
        readLimbs (generatorCopied s).mem ((frame s).base + BitVec.ofNat 64 (1024 + 8 * i)) =
          readLimbs s.mem ((constants base).base + BitVec.ofNat 64 (208 + 8 * i)) := by
    intro i h
    have bound : i + 4 ≤ 8 := by rcases h with rfl | rfl <;> decide
    have memory := copied_limbs (generator_ready c yes) i bound (by decide)
    obtain ⟨src, dst⟩ := generator_ranges c yes
    rw [src, dst] at memory
    unfold regionSlice at memory
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at memory
    exact memory.trans (read_limbs_on c.tableRead.valid (generator_table_same c) _ (by change 208 + 8 * i + 32 ≤ 368; omega))
  rcases part with rfl | rfl
  · exact canRead 0 (Or.inl rfl)
  · exact canRead 4 (Or.inr rfl)

private theorem generator_z {base : Addr} {s : CPU} (c : Invocation base s) (yes : valid (inputValue s) = true) :
    readLimbs (mulPrepared s).mem ((frame s).base + 1088#64) =
      readLimbs s.mem ((constants base).base + 40#64) := by
  have lit (p : Addr) (inside : (constants base).Contains p) :
      (unitLocated s).mem.cells p = s.mem.cells p := by
    have gen := generator_ready c yes
    have genFit : 1024 + 8 * 8 ≤ (frame s).bytes := by change 1088 ≤ 1392; decide
    obtain ⟨_, dst⟩ := generator_ranges c yes
    rw [show (unitLocated s).mem = (generatorCopied s).mem from (located _ (-0x4c4#64)).memory, gen.memory, dst]
    rw [show (regionSlice (frame s) 1024 96).base = (regionSlice (frame s) 1024 64).base from rfl]
    rw [write_slice_outside _ _ c.memoryRead.valid 1024 8 genFit _ p (fun hit =>
      c.frameTable p ⟨regionSlice_inside _ _ _ c.memoryRead.valid genFit p hit, inside⟩)]
    exact generator_table_same c p inside
  have coords := copied_limbs (unit_ready c yes) 0 (by decide) (by decide)
  obtain ⟨src, dst⟩ := unit_ranges c yes
  rw [src, dst] at coords
  change readLimbs (mulPrepared s).mem ((frame s).base + 1088#64 + 0#64) =
    readLimbs (unitLocated s).mem ((constants base).base + 40#64 + 0#64) at coords
  simp only [BitVec.add_zero] at coords
  exact coords.trans (read_limbs_on c.tableRead.valid lit 40 (by change 40 + 32 ≤ 368; decide))

theorem prepared_generator {base : Addr} {s : CPU} (c : Invocation base s) (yes : valid (inputValue s) = true) :
    pointAt (mulPrepared s) ((frame s).base + 1024#64) = residues generator := by
  have x := generator_lit c yes 0 (Or.inl rfl)
  have y := generator_lit c yes 32 (Or.inr rfl)
  have z := generator_z c yes
  change readLimbs (mulPrepared s).mem ((frame s).base + 1024#64) =
    readLimbs s.mem ((constants base).base + 208#64) at x
  change readLimbs (mulPrepared s).mem ((frame s).base + 1056#64) =
    readLimbs s.mem ((constants base).base + 240#64) at y
  unfold pointAt residues
  rw [BitVec.add_assoc, BitVec.add_assoc]
  change (⟨(readLimbs (mulPrepared s).mem ((frame s).base + 1024#64)).value,
    (readLimbs (mulPrepared s).mem ((frame s).base + 1056#64)).value,
    (readLimbs (mulPrepared s).mem ((frame s).base + 1088#64)).value⟩ : PointAdd.Point Nat) = _
  rw [x, y, z, c.generatorX, c.generatorY, c.unitLiteral]

end Crypto.Secp256k1.PublicKey.RISCV64
