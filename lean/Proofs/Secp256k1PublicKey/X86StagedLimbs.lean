import Proofs.Secp256k1PublicKey.X86PreparedMemory
import Proofs.Secp256k1PointAffine.Arithmetic
import Proofs.P256PointLoad.X86Arithmetic

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView)
open Crypto.P256.PointAdd.X86_64 (CopyLayout Copied source destination copied_word)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.PointLoad.X86_64 (limbs view_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

set_option maxRecDepth 23000
set_option maxHeartbeats 2600000

structure TableValues (base : Val) (s : Cpu) : Prop where
  prime : (readLimbs (byteView s.mem) (constants base).base).value = PointAdd.prime
  inverse : (s.mem.readSize .q ((constants base).base + 32#64)).toNat = 0xd838091dd2253531
  unit : (readLimbs (byteView s.mem) ((constants base).base + 40#64)).value = generator.z.raw.val
  x : (readLimbs (byteView s.mem) ((constants base).base + 208#64)).value = generator.x.raw.val
  y : (readLimbs (byteView s.mem) ((constants base).base + 240#64)).value = generator.y.raw.val
  coefficient : (readLimbs (byteView s.mem) ((constants base).base + 272#64)).value = PointAdd.coefficient.raw.val
  exponent : (readLimbs (byteView s.mem) ((constants base).base + 336#64)).value = PointAffine.exponent

private theorem copy_block (shape : CopyLayout) (s t : Cpu) (n k : Nat) (copy : Copied shape s t n)
    (fits : n ≤ 12) (block : 4 * k + 4 ≤ n) :
    readLimbs (byteView t.mem) ((destination shape s).base + BitVec.ofNat 64 (32 * k)) =
      readLimbs (byteView s.mem) ((source shape s).base + BitVec.ofNat 64 (32 * k)) := by
  have target : destination shape t = destination shape s := by
    simp [destination, copy.registers _ shape.notTarget]
  have word (j : Nat) (bound : j < 4) :=
    copied_word shape s t copy (4 * k + j) (by omega) fits
  have shifted (j : Nat) : 8 * (4 * k + j) = 32 * k + 8 * j := by omega
  have first := word 0 (by decide)
  have second := word 1 (by decide)
  have third := word 2 (by decide)
  have fourth := word 3 (by decide)
  rw [target, shifted] at first second third fourth
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc, Nat.mul_zero, Nat.add_zero] at first second third fourth
  unfold readLimbs
  rw [first, second, third, fourth]

attribute [local irreducible] tested scalarSaved generatorLocated generatorCopied unitLocated mulPrepared mulEntered

private theorem old_table {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s)
    (yes : valid (inputValue s) = true) :
    (∀ p, (constants base).Contains p → (byteView (generatorLocated s).mem).cells p = (byteView s.mem).cells p) ∧
    (∀ p, (constants base).Contains p → (byteView (unitLocated s).mem).cells p = (byteView s.mem).cells p) := by
  have prep := prepare_mul c yes
  obtain ⟨scalar, gen, _⟩ := setup_memory_frames c yes
  have old (p : Val) (near : (constants base).Contains p) :
      (byteView (scalarSaved s).mem).cells p = (byteView s.mem).cells p := by
    have away : ¬(frame s).Contains p := fun hit => c.frameTable p ⟨hit, near⟩
    have key : ¬(local32 s 0).Contains p := fun hit => away
      (regionSlice_inside _ 920 32 c.stackRead.valid (by change 952 ≤ 1264; decide) p hit)
    rw [(native_gate c).memory, (enter_native c).memory] at scalar
    exact (scalar p key).trans (view_cells _ _ p (framed_outside c p away))
  refine ⟨fun p near => ?_, fun p near => ?_⟩
  · rw [prep.generator.memory]
    exact old p near
  · rw [prep.modulus.memory]
    refine (gen p ?_).trans (old p near)
    exact fun hit => c.frameTable p
      ⟨regionSlice_inside _ 952 64 c.stackRead.valid (by change 1016 ≤ 1264; decide) p hit, near⟩

theorem staging_values {base : Val} {a : Authority} {s : Cpu} (c : Entry base a s)
    (yes : valid (inputValue s) = true) :
    readLimbs (byteView (mulPrepared s).mem) (local32 s 0).base = limbs (tested s) ∧
    readLimbs (byteView (mulPrepared s).mem) (local32 s 32).base =
      readLimbs (byteView s.mem) ((constants base).base + 208#64) ∧
    readLimbs (byteView (mulPrepared s).mem) (local32 s 64).base =
      readLimbs (byteView s.mem) ((constants base).base + 240#64) ∧
    readLimbs (byteView (mulPrepared s).mem) (local32 s 96).base =
      readLimbs (byteView s.mem) ((constants base).base + 40#64) := by
  have prep := prepare_mul c yes
  obtain ⟨_, gen, unit⟩ := setup_memory_frames c yes
  obtain ⟨holdG, holdU⟩ := old_table c yes
  have xY (off : Nat) (room : off + 32 ≤ 1016) : ∀ p,
      (regionSlice (frame s) off 32).Contains p →
      (byteView (mulPrepared s).mem).cells p = (byteView (generatorCopied s).mem).cells p := by
    intro p here
    apply unit p
    exact fun hit => regionSlices_disjoint _ off 32 1016 32 c.stackRead.valid room
      (by change 1048 ≤ 1264; decide) p ⟨here, hit⟩
  have keepK (p : Val) (inside : (local32 s 0).Contains p) :
      (byteView (generatorCopied s).mem).cells p = (byteView (scalarSaved s).mem).cells p :=
    gen p (fun hit => regionSlices_disjoint _ 920 32 952 64 c.stackRead.valid (by decide)
      (by change 1016 ≤ 1264; decide) p ⟨inside, hit⟩)
  have readK := read_limbs_on (regionSlice_valid _ 920 32 c.stackRead.valid
    (by change 952 ≤ 1264; decide)) keepK 0 (by change 32 ≤ 32; decide)
  have readBlock (off : Nat) (room : off + 32 ≤ 1016) :
      readLimbs (byteView (mulPrepared s).mem) (regionSlice (frame s) off 32).base =
        readLimbs (byteView (generatorCopied s).mem) (regionSlice (frame s) off 32).base := by
    have eq := read_limbs_on (regionSlice_valid _ off 32 c.stackRead.valid
      (by change off + 32 ≤ 1264; omega)) (xY off room) 0 (by change 32 ≤ 32; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq
  have x := copy_block _ _ _ 8 0 prep.copied (by decide) (by decide)
  have y := copy_block _ _ _ 8 1 prep.copied (by decide) (by decide)
  have z := copy_block _ _ _ 4 0 prep.unit (by decide) (by decide)
  rw [prep.generatorSource, prep.generatorDest] at x y
  rw [prep.unitSource, prep.unitDest] at z
  simp only [regionSlice, Nat.mul_zero, Nat.mul_one, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc] at x y z
  have xx := read_limbs_on c.tableRead.valid holdG 208 (by change 240 ≤ 368; decide)
  have yy := read_limbs_on c.tableRead.valid holdG 240 (by change 272 ≤ 368; decide)
  have zz := read_limbs_on c.tableRead.valid holdU 40 (by change 72 ≤ 368; decide)
  refine ⟨?_, (readBlock 952 (by decide)).trans (x.trans xx),
    (readBlock 984 (by decide)).trans (y.trans yy), z.trans zz⟩
  have first : readLimbs (byteView (mulPrepared s).mem) (local32 s 0).base =
      readLimbs (byteView (generatorCopied s).mem) (local32 s 0).base := readBlock 920 (by decide)
  have second : readLimbs (byteView (generatorCopied s).mem) (local32 s 0).base =
      readLimbs (byteView (scalarSaved s).mem) (local32 s 0).base := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readK
  exact first.trans (second.trans (scalar_written c yes))

end Crypto.Secp256k1.PublicKey.X86_64
