import Proofs.Secp256k1PointMul.RISCVEntryInfinity

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

theorem entered_work {base : Addr} {s : CPU} (c : Invocation base s) :
    Work base (entered s) ∧ WithScalar (entered s) ∧
      scalarValue (entered s) = (readLimbs s.mem (exponent s).base).value := by
  obtain ⟨entry, pc, counter, refs, mem⟩ := entered_boundary c
  let t := entered s
  have workspaceShape := inner_slice entry.stack
  have r := entry.keeps_read c.stackRead
  have w := entry.keeps_write c.stackWrite
  have readable : Readable t.mem (workspace t) := by
    rw [workspaceShape]
    exact ⟨regionSlice_valid _ _ _ r.valid (by change 880 ≤ 992; decide),
      fun p h => r.read p (regionSlice_inside _ _ _ r.valid (by change 880 ≤ 992; decide) p h)⟩
  have writable : Writable t.mem (workspace t) := by
    rw [workspaceShape]
    exact ⟨regionSlice_valid _ _ _ w.valid (by change 880 ≤ 992; decide),
      fun p h => w.write p (regionSlice_inside _ _ _ w.valid (by change 880 ≤ 992; decide) p h)⟩
  have inside p : (workspace t).Contains p → (frame s).Contains p := by
    rw [workspaceShape]
    exact regionSlice_inside _ _ _ w.valid (by change 880 ≤ 992; decide) p
  have tbl p (hit : (tableAt base).Contains p) : t.mem.cells p = s.mem.cells p :=
    entry.outside p (fun near => c.frameTable p ⟨near, hit⟩)
  have prime := read_limbs_on c.table.valid tbl 0 (by change 32 ≤ 304; decide)
  have inv := read_word_on c.table.valid tbl 32 (by change 40 ≤ 304; decide)
  have coeff := read_limbs_on c.table.valid tbl 272 (by change 304 ≤ 304; decide)
  simp only [BitVec.add_zero] at prime
  have sum : (t.reg 2#5).toNat + 400 = (s.reg 2#5).toNat := by
    rw [entry.stack]
    exact frame_base_end (s.reg 2#5) 400 (by have := c.stackAvailable; omega)
  have capacity : 592 ≤ (t.reg 2#5).toNat := by have := c.stackAvailable; omega
  have aligned : (t.reg 2#5).toNat % 16 = 0 := by have := c.stackAligned; omega
  have scalarShape : scalarRegion t = exponent s := by simp only [t, scalarRegion, exponent, refs.scalar]
  refine ⟨⟨capacity, aligned, readable, writable, entry.keeps_read c.table, c.tableAligned,
    (fun p h => c.frameTable p ⟨inside p h.1, h.2⟩),
    (congrArg (·.value) prime).trans c.tablePrime, (congrArg BitVec.toNat inv).trans c.tableInverse,
    (congrArg (·.value) coeff).trans c.tableCoefficient, entry.path.keeps_code c.loaded,
    fun i => entry.path.keeps_exec (c.executable i)⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [scalarShape]
    exact entry.keeps_read c.exponentRead
  · rw [scalarShape]
    exact c.scalarAligned
  · rw [scalarShape]
    exact fun p h => c.frameScalar p ⟨inside p h.1, h.2⟩
  · have exponentRead := read_limbs_on c.exponentRead.valid
      (fun p hit => entry.outside p (fun near => c.frameScalar p ⟨near, hit⟩)) 0 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at exponentRead
    unfold scalarValue
    rw [show scalarRegion (entered s) = exponent s from scalarShape]
    exact congrArg (·.value) exponentRead

theorem saved_before_rounds {base : Addr} {s : CPU} (c : Invocation base s) (i : Fin 13) :
    (entered s).mem.read64 ((saved s).base + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  obtain ⟨_, _, _, saveMem⟩ := save_entry c
  obtain ⟨_, _, _, ptrMem⟩ := point_pointers c
  obtain ⟨_, _, _, copied⟩ := copy_initial c
  obtain ⟨_, _, _, _, _, zeroLeft⟩ := zero_initial_x c
  obtain ⟨_, _, _, one⟩ := copy_initial_y c
  obtain ⟨_, _, _, _, _, zeroRight⟩ := zero_initial_z c
  obtain ⟨_, _, _, _, seedMem⟩ := entered_boundary c
  have apart : (regionSlice (frame s) 0 880).Disjoint (saved s) := by
    rw [saved_slice]
    exact regionSlices_disjoint _ 0 880 880 104 c.stackRead.valid (by decide) (by change 984 ≤ 992; decide)
  have valid : (saved s).Valid := by
    rw [saved_slice]
    exact regionSlice_valid _ 880 104 c.stackRead.valid (by change 984 ≤ 992; decide)
  have same p (hit : (saved s).Contains p) : (entered s).mem.cells p = (savedCPU s).mem.cells p := by
    have away : ¬(regionSlice (frame s) 0 880).Contains p := fun near => apart p ⟨near, hit⟩
    have x : ¬(regionSlice (frame s) 592 32).Contains p := fun near =>
      away (Crypto.HMACSHA256.regionSlice_subset _ 592 32 0 880 c.stackRead.valid
        (by decide) (by decide) (by change 880 ≤ 992; decide) p near)
    have z : ¬(regionSlice (frame s) 656 32).Contains p := fun near =>
      away (Crypto.HMACSHA256.regionSlice_subset _ 656 32 0 880 c.stackRead.valid
        (by decide) (by decide) (by change 880 ≤ 992; decide) p near)
    rw [seedMem, zeroRight p z, one.localOnly p away, zeroLeft p x, copied.localOnly p away, ptrMem]
  have observed := read_word_on valid same (8 * i.val) (by change 8 * i.val + 8 ≤ 104; omega)
  have initial : (savedCPU s).mem.read64 ((saved s).base + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register := by
    change (execute saveCode s).mem.read64 _ = _
    rw [saveMem]
    exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)
  exact observed.trans initial

end Crypto.Secp256k1.PointMul.RISCV64
