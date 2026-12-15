import Proofs.Secp256k1ECDH.ARMPrepareMul

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (valid)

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

theorem local32_valid {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (off : Nat) (fits : off + 32 ≤ 384) :
    (local32 s off).Valid :=
  regionSlice_valid _ _ _ c.frameRead.valid (by change 928 + off + 32 ≤ 1312; omega)

theorem local32_inside {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (off : Nat) (fits : off + 32 ≤ 384) :
    ∀ p, (local32 s off).Contains p → (frame s).Contains p :=
  regionSlice_inside _ _ _ c.frameRead.valid (by change 928 + off + 32 ≤ 1312; omega)

theorem local32_disjoint {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s)
    (i j : Nat) (ordered : i + 32 ≤ j) (fits : j + 32 ≤ 384) :
    (local32 s i).Disjoint (local32 s j) :=
  regionSlices_disjoint _ _ _ _ _ c.frameRead.valid (by omega) (by change 928 + j + 32 ≤ 1312; omega)

theorem write_outside (m : Memory) (r : Region) (length : r.bytes = 32)
    (extent : r.Valid) (data : Words) (p : BitVec 64) (outside : ¬r.Contains p) :
    (writeLimbs m r.base data).cells p = m.cells p := by
  have h := caller_outside_delta r extent p outside
  rw [length] at h
  exact writeWords_outside _ _ _ 4 p h

private theorem step_outside {base : BitVec 64} {s t u : State} [Prefix s] (c : Entry base s)
    (off : Nat) (fits : off + 32 ≤ 384) (w : Words)
    (mem : u.mem = writeLimbs t.mem (local32 s off).base w)
    (p : BitVec 64) (outside : ¬(frame s).Contains p) : u.mem.cells p = t.mem.cells p := by
  rw [mem]
  exact write_outside _ _ rfl (local32_valid c off fits) _ p
    (fun hit => outside (local32_inside c off fits p hit))

structure SetupMemory (base : BitVec 64) (s : State) [Prefix s] : Prop where
  scalar : (mulPrepared s).mem = writeLimbs (entered s).mem (local32 s 0).base (limbs (tested s))
  outside : ∀ p, ¬ (frame s).Contains p → (mulPrepared s).mem.cells p = s.mem.cells p

theorem prepared_memory {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s)
    (yes : valid (inputValue s) = true) : SetupMemory base s := by
  have prep := prepare_mul c yes
  have mem := prep.scalar.memory
  have loc := local32_address prep.scalarSP 0
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at loc
  rw [(native_gate c).memory,← loc] at mem
  exact ⟨mem, fun p away => (step_outside c 0 (by decide) _ mem p away).trans (c.facts.outside p away)⟩

theorem local_kept {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) (p q : Nat)
    (apart : (local32 s p).Disjoint (local32 s q)) (pFit : p + 32 ≤ 384) (qFit : q + 32 ≤ 384)
    (m : Memory) (w : Words) :
    readLimbs (writeLimbs m (local32 s p).base w) (local32 s q).base = readLimbs m (local32 s q).base := by
  have same := kept_limbs m _ _ w rfl (local32_valid c p pFit) (local32_valid c q qFit) apart
    0 (by change 32 ≤ 32; decide)
  change readLimbs (writeLimbs m (local32 s p).base w) ((local32 s q).base + 0#64) =
    readLimbs m ((local32 s q).base + 0#64) at same
  rwa [BitVec.add_zero] at same

theorem prepared_limbs {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s)
    (yes : valid (inputValue s) = true) :
    readLimbs (mulPrepared s).mem (local32 s 0).base = limbs (tested s) ∧
    PointAdd.ARM64.readPoint (mulPrepared s) (local32 s 32).base =
      PointAdd.ARM64.residues (peerPoint s) := by
  have prep := prepared_memory c yes
  have same (i : Nat) (pos : 32 ≤ i) (fit : i + 32 ≤ 384) :
      readLimbs (mulPrepared s).mem (local32 s i).base = readLimbs (entered s).mem (local32 s i).base := by
    rw [prep.scalar]
    exact local_kept c 0 i (local32_disjoint c _ _ pos fit) (by decide) fit _ _
  constructor
  · rw [prep.scalar,read_written_limbs]
  · have addr : (local32 s 32).base = s.sp - 384#64 + 32#64 := by
      rw [local32_address c.facts.stack,c.facts.stack]
    have held := c.limbs
    rw [← addr] at held
    unfold PointAdd.ARM64.readPoint at held ⊢
    have shift (n : Nat) :
        (local32 s 32).base + BitVec.ofNat 64 n = (local32 s (32 + n)).base := by
      change (frame s).base + 960#64 + BitVec.ofNat 64 n = (frame s).base + BitVec.ofNat 64 (928 + (32 + n))
      rw [show 928 + (32 + n) = 960 + n by omega, BitVec.ofNat_add, BitVec.add_assoc]
    rw [show (local32 s 32).base + 32#64 = (local32 s 64).base from shift 32,
      show (local32 s 32).base + 64#64 = (local32 s 96).base from shift 64] at held ⊢
    rw [same 32 (by decide) (by decide), same 64 (by decide) (by decide), same 96 (by decide) (by decide)]
    exact held

end Crypto.Secp256k1.ECDH.ARM64
