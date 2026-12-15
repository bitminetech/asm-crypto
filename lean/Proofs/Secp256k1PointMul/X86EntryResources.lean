import Proofs.Secp256k1PointMul.X86EntryInfinity
import Proofs.Secp256k1PointMul.X86Loop

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem entered_work {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Work base a (entered s) ∧ WithScalar a (entered s) ∧
    scalarValue (entered s) = (readLimbs (byteView s.mem) (exponent s).base).value := by
  obtain ⟨path, _, _, refs, _⟩ := entered_boundary c
  let t := entered s
  have shape := inner_slice path.stack
  have readable : Readable a (workspace t) := by
    rw [shape]
    exact ⟨regionSlice_valid _ _ _ c.stackRead.valid (by change 856 ≤ 912; decide),
      fun p h => c.stackRead.grant p (regionSlice_inside _ _ _ c.stackRead.valid (by change 856 ≤ 912; decide) p h)⟩
  have writable : Writable a (workspace t) := by
    rw [shape]
    exact ⟨regionSlice_valid _ _ _ c.stackWrite.valid (by change 856 ≤ 912; decide),
      fun p h => c.stackWrite.grant p (regionSlice_inside _ _ _ c.stackWrite.valid (by change 856 ≤ 912; decide) p h)⟩
  have inside p : (workspace t).Contains p → (frame s).Contains p := by
    rw [shape]
    exact regionSlice_inside _ _ _ c.stackRead.valid (by change 856 ≤ 912; decide) p
  have tbl p (hit : (tableAt base).Contains p) : (byteView t.mem).cells p = (byteView s.mem).cells p := by
    simp only [byteView, Arm64.Memory.ofFn]
    exact congrArg (fun x => some (none, x)) (path.outside p (fun near => c.frameTable p ⟨near, hit⟩))
  have prime := read_limbs_on c.tableRead.valid tbl 0 (by change 32 ≤ 304; decide)
  have inv := read_word_on c.tableRead.valid tbl 32 (by change 40 ≤ 304; decide)
  have coeff := read_limbs_on c.tableRead.valid tbl 272 (by change 304 ≤ 304; decide)
  simp only [BitVec.add_zero] at prime
  have aligned : (t.regs.get .rsp).toNat % 16 = 0 := by
    change ((entered s).regs.get .rsp).toNat % 16 = 0
    rw [path.stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.aligned]
    decide
  have scalarShape : scalarRegion t = exponent s := by simp only [t, scalarRegion, exponent, refs.scalar]
  refine ⟨⟨path.live, aligned, readable, writable, c.tableRead, (fun p h => c.frameTable p ⟨inside p h.1, h.2⟩),
    c.tableReadonly, (congrArg (·.value) prime).trans c.primeWord, ?_,
    (congrArg (·.value) coeff).trans c.coefficientWord, path.code c, c.executable, c.canonicalCode⟩,
    ⟨scalarShape.symm ▸ c.exponentRead, ?_⟩, ?_⟩
  · rw [byteView_read64, inv, ← byteView_read64]
    exact c.inverseWord
  · rw [scalarShape]
    exact fun p h => c.frameExponent p ⟨inside p h.1, h.2⟩
  · have reads p (hit : (exponent s).Contains p) : (byteView t.mem).cells p = (byteView s.mem).cells p := by
      simp only [byteView, Arm64.Memory.ofFn]
      exact congrArg (fun x => some (none, x)) (path.outside p (fun near => c.frameExponent p ⟨near, hit⟩))
    have raw := read_limbs_on c.exponentRead.valid reads 0 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at raw
    unfold scalarValue
    rw [scalarShape]
    have bridge m p : Crypto.P256.ModMul.X86_64.readLimbs m p = readLimbs (byteView m) p := by
      unfold Crypto.P256.ModMul.X86_64.readLimbs readLimbs
      simp only [byteView_read64]
    rw [bridge, raw]

end Crypto.Secp256k1.PointMul.X86_64
