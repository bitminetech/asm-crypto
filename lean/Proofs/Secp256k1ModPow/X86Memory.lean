import Proofs.Secp256k1ModPow.X86Initialize
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.Kzg.FrMul.X86_64 (outputWord)

theorem read_word_of_agreement (before after : Mem) (r : Region) (valid : r.Valid)
    (same : ∀ p, r.Contains p → after.read p = before.read p)
    (off : Nat) (fits : off + 8 ≤ r.bytes) :
    after.readSize .q (r.base + BitVec.ofNat 64 off) = before.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset r valid _ (by omega))

theorem read_limbs_of_agreement (before after : Mem) (r : Region) (valid : r.Valid) (size : 32 ≤ r.bytes)
    (same : ∀ p, r.Contains p → after.read p = before.read p) :
    readLimbs after r.base = readLimbs before r.base := by
  have first := read_word_of_agreement before after r valid same 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at first
  unfold readLimbs
  rw [first, read_word_of_agreement before after r valid same 8 (by omega),
    read_word_of_agreement before after r valid same 16 (by omega),
    read_word_of_agreement before after r valid same 24 (by omega)]

theorem write_one_outside (m : Mem) (r : Region) (valid : r.Valid) (space : 8 ≤ r.bytes)
    (v p : Val) (apart : ¬ r.Contains p) :
    (m.writeSize .q r.base v).read p = m.read p := by
  have stay := writeWords_outside (byteView m) r.base (fun _ => v) 1 p
    (space.trans (caller_outside_delta _ valid p apart))
  rw [show writeWords (byteView m) r.base (fun _ => v) 1 = (byteView m).write64 r.base v by simp [writeWords],
    ← byteView_write64] at stay
  simpa only [byteView_read] using read8_of_cell p stay

theorem written_word {m out : Mem} (p : Val) (w : Words)
    (memory : byteView out = writeWords (byteView m) p (outputWord w) 4) (i : Fin 4) :
    out.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = outputWord w i.val := by
  rw [byteView_read64, memory]
  exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem written_limbs {m out : Mem} (p : Val) (w : Words)
    (memory : byteView out = writeWords (byteView m) p (outputWord w) 4) :
    readLimbs out p = w := by
  have first := written_word p w memory 0
  change out.readSize .q (p + 0#64) = w.low at first
  rw [BitVec.add_zero] at first
  have second : out.readSize .q (p + 8#64) = w.midLow := written_word p w memory 1
  have third : out.readSize .q (p + 16#64) = w.midHigh := written_word p w memory 2
  have fourth : out.readSize .q (p + 24#64) = w.high := written_word p w memory 3
  unfold readLimbs
  rw [first, second, third, fourth]

theorem written_outside {m out : Mem} (r : Region) (valid : r.Valid) (space : 32 ≤ r.bytes) (w : Words)
    (memory : byteView out = writeWords (byteView m) r.base (outputWord w) 4) (p : Val) (apart : ¬ r.Contains p) :
    out.read p = m.read p := by
  have stay := writeWords_outside (byteView m) r.base (outputWord w) 4 p
    (space.trans (caller_outside_delta _ valid p apart))
  rw [← memory] at stay
  simpa only [byteView_read] using read8_of_cell p stay

end Crypto.Secp256k1.ModPow.X86_64
