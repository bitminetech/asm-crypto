import Proofs.Secp256k1PublicKey.ARMPrepareMul

namespace Crypto.Secp256k1.PublicKey.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs readLimbs)
open Crypto.P256.PointLoad (read_limbs_on kept_limbs read_written_limbs)
open Crypto.P256.PointLoad.ARM64 (limbs)

set_option maxRecDepth 25000
set_option maxHeartbeats 1800000

def local32 (s : State) (off : Nat) : Region := regionSlice (frame s) (928 + off) 32

theorem local32_address {s t : State} (sp : t.sp = s.sp - 384#64) (off : Nat) :
    (local32 s off).base = t.sp + BitVec.ofNat 64 off := (local_address sp off).symm

theorem local32_valid {base : BitVec 64} {s : State} (c : Entry base s) (off : Nat) (fits : off + 32 ≤ 384) :
    (local32 s off).Valid :=
  regionSlice_valid _ _ _ c.frameRead.valid (by change 928 + off + 32 ≤ 1312; omega)

theorem local32_inside {base : BitVec 64} {s : State} (c : Entry base s) (off : Nat) (fits : off + 32 ≤ 384) :
    ∀ p, (local32 s off).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frameRead.valid (by change 928 + off + 32 ≤ 1312; omega)

theorem local32_disjoint {base : BitVec 64} {s : State} (c : Entry base s)
    (i j : Nat) (ordered : i + 32 ≤ j) (fits : j + 32 ≤ 384) :
    (local32 s i).Disjoint (local32 s j) :=
  regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by omega) (by change 928 + j + 32 ≤ 1312; omega)

theorem write_outside (m : Memory) (r : Region) (length : r.bytes = 32)
    (extent : r.Valid) (data : Words) (p : BitVec 64) (outside : ¬r.Contains p) :
    (writeLimbs m r.base data).cells p = m.cells p := by
  have h := caller_outside_delta r extent p outside
  rw [length] at h
  exact writeWords_outside _ _ _ 4 p h

private theorem step_outside {base : BitVec 64} {s t u : State} (c : Entry base s)
    (off : Nat) (fits : off + 32 ≤ 384) (w : Words)
    (mem : u.mem = writeLimbs t.mem (local32 s off).base w)
    (p : BitVec 64) (outside : ¬(frame s).Contains p) : u.mem.cells p = t.mem.cells p := by
  rw [mem]
  exact write_outside _ _ rfl (local32_valid c off fits) _ p
    (fun hit => outside (local32_inside c off fits p hit))

structure SetupMemory (base : BitVec 64) (s : State) : Prop where
  scalar :
    (scalarSaved s).mem = writeLimbs (framed s).mem (local32 s 0).base (limbs (tested s))
  first :
    (copiedX s).mem = writeLimbs (scalarSaved s).mem (local32 s 32).base
      (readLimbs s.mem ((constants base).base + 208#64))
  second :
    (copiedY s).mem = writeLimbs (copiedX s).mem (local32 s 64).base
      (readLimbs s.mem ((constants base).base + 240#64))
  unit :
    (mulPrepared s).mem = writeLimbs (copiedY s).mem (local32 s 96).base
      (readLimbs s.mem ((constants base).base + 40#64))
  outside : ∀ p, ¬(frame s).Contains p → (mulPrepared s).mem.cells p = s.mem.cells p

theorem prepared_memory {base : BitVec 64} {s : State} (c : Entry base s) (yes : valid (inputValue s) = true) :
    SetupMemory base s := by
  have prep := prepare_mul c yes
  have gate := native_gate c
  have before := enter_native c
  have scalarAddr : (local32 s 0).base = (tested s).sp := by
    have addr := local32_address prep.scalarSP 0
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using addr
  have scalar : (scalarSaved s).mem = writeLimbs (framed s).mem (local32 s 0).base (limbs (tested s)) := by
    rw [prep.scalar.memory, gate.memory, before.memory, scalarAddr]
  have gsp := prep.generator.sp.trans (prep.scalar.sp.trans prep.scalarSP)
  have gaddr : (local32 s 32).base = (generatorLocated s).sp + 32#64 := local32_address gsp 32
  have gOutside p (away : ¬(frame s).Contains p) : (generatorLocated s).mem.cells p = s.mem.cells p :=
    (congrArg (fun m => m.cells p) prep.generator.memory).trans ((step_outside c 0 (by decide) _ scalar p away).trans
      (framed_outside c p away))
  have literalX : readLimbs (generatorLocated s).mem ((constants base).base + 208#64) =
      readLimbs s.mem ((constants base).base + 208#64) :=
    read_limbs_on c.table.valid (fun p hit => gOutside p (fun near => c.frameTable p ⟨near, hit⟩))
      208 (by change 240 ≤ 368; decide)
  have first : (copiedX s).mem = writeLimbs (scalarSaved s).mem (local32 s 32).base
      (readLimbs s.mem ((constants base).base + 208#64)) := by
    rw [prep.first.memory]
    change writeLimbs (generatorLocated s).mem ((generatorLocated s).sp + 32#64)
      (readLimbs (generatorLocated s).mem ((generatorLocated s).readReg64 .x17 + 0#64)) = _
    rw [prep.generatorAddress, BitVec.add_zero, literalX, prep.generator.memory, gaddr]
  have xOutside p (away : ¬(frame s).Contains p) : (copiedX s).mem.cells p = s.mem.cells p :=
    (step_outside c 32 (by decide) _ first p away).trans
      ((step_outside c 0 (by decide) _ scalar p away).trans (framed_outside c p away))
  have literalY : readLimbs (copiedX s).mem ((constants base).base + 240#64) =
      readLimbs s.mem ((constants base).base + 240#64) :=
    read_limbs_on c.table.valid (fun p hit => xOutside p (fun near => c.frameTable p ⟨near, hit⟩))
      240 (by change 272 ≤ 368; decide)
  have yaddr : (local32 s 64).base = (copiedX s).sp + 64#64 := local32_address (prep.first.sp.trans gsp) 64
  have second : (copiedY s).mem = writeLimbs (copiedX s).mem (local32 s 64).base
      (readLimbs s.mem ((constants base).base + 240#64)) := by
    rw [prep.second.memory]
    change writeLimbs (copiedX s).mem ((copiedX s).sp + 64#64)
      (readLimbs (copiedX s).mem ((copiedX s).readReg64 .x17 + 32#64)) = _
    rw [prep.first.table, prep.generatorAddress, BitVec.add_assoc]
    rw [show 208#64 + 32#64 = 240#64 from rfl, literalY, yaddr]
  have uOutside p (away : ¬(frame s).Contains p) : (unitLocated s).mem.cells p = s.mem.cells p :=
    (congrArg (fun m => m.cells p) prep.modulus.memory).trans
      ((step_outside c 64 (by decide) _ second p away).trans (xOutside p away))
  have literalZ : readLimbs (unitLocated s).mem ((constants base).base + 40#64) =
      readLimbs s.mem ((constants base).base + 40#64) :=
    read_limbs_on c.table.valid (fun p hit => uOutside p (fun near => c.frameTable p ⟨near, hit⟩))
      40 (by change 72 ≤ 368; decide)
  have zaddr : (local32 s 96).base = (unitLocated s).sp + 96#64 :=
    local32_address (prep.modulus.sp.trans (prep.second.sp.trans (prep.first.sp.trans gsp))) 96
  have unit : (mulPrepared s).mem = writeLimbs (copiedY s).mem (local32 s 96).base
      (readLimbs s.mem ((constants base).base + 40#64)) := by
    rw [prep.unit.memory]
    change writeLimbs (unitLocated s).mem ((unitLocated s).sp + 96#64)
      (readLimbs (unitLocated s).mem ((unitLocated s).readReg64 .x17 + 40#64)) = _
    rw [prep.modulusAddress, literalZ, prep.modulus.memory, zaddr]
  exact ⟨scalar, first, second, unit, fun p away =>
    (step_outside c 96 (by decide) _ unit p away).trans
      ((step_outside c 64 (by decide) _ second p away).trans (xOutside p away))⟩

theorem local_kept {base : BitVec 64} {s : State} (c : Entry base s) (p q : Nat)
    (apart : (local32 s p).Disjoint (local32 s q)) (pFit : p + 32 ≤ 384) (qFit : q + 32 ≤ 384)
    (m : Memory) (w : Words) :
    readLimbs (writeLimbs m (local32 s p).base w) (local32 s q).base = readLimbs m (local32 s q).base := by
  have same := kept_limbs m _ _ w rfl (local32_valid c p pFit) (local32_valid c q qFit) apart
    0 (by change 32 ≤ 32; decide)
  change readLimbs (writeLimbs m (local32 s p).base w) ((local32 s q).base + 0#64) =
    readLimbs m ((local32 s q).base + 0#64) at same
  rwa [BitVec.add_zero] at same

theorem prepared_limbs {base : BitVec 64} {s : State} (c : Entry base s)
    (yes : valid (inputValue s) = true) :
    readLimbs (mulPrepared s).mem (local32 s 0).base = limbs (tested s) ∧
    readLimbs (mulPrepared s).mem (local32 s 32).base = readLimbs s.mem ((constants base).base + 208#64) ∧
    readLimbs (mulPrepared s).mem (local32 s 64).base = readLimbs s.mem ((constants base).base + 240#64) ∧
    readLimbs (mulPrepared s).mem (local32 s 96).base = readLimbs s.mem ((constants base).base + 40#64) := by
  have state := prepared_memory c yes
  have retain (i j : Nat) (ordered : i + 32 ≤ j) (fits : j + 32 ≤ 384) (m : Memory) (w : Words) :
      readLimbs (writeLimbs m (local32 s j).base w) (local32 s i).base = readLimbs m (local32 s i).base :=
    local_kept c j i (fun p h => local32_disjoint c i j ordered fits p ⟨h.2, h.1⟩) fits (by omega) m w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [state.unit, retain 0 96 (by decide) (by decide), state.second, retain 0 64 (by decide) (by decide),
      state.first, retain 0 32 (by decide) (by decide), state.scalar, read_written_limbs]
  · rw [state.unit, retain 32 96 (by decide) (by decide), state.second, retain 32 64 (by decide) (by decide),
      state.first, read_written_limbs]
  · rw [state.unit, retain 64 96 (by decide) (by decide), state.second, read_written_limbs]
  · rw [state.unit, read_written_limbs]

end Crypto.Secp256k1.PublicKey.ARM64
