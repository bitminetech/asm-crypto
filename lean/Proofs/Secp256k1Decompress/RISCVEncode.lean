import Proofs.Secp256k1Decompress.RISCVAffineRun
import Proofs.Secp256k1PublicKey.RISCVSerializeGrants

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.Secp256k1.PublicKey.RISCV64
open Crypto.RISCV64 (Addr CPU Reg Access Width)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar observations DataGrants dataGrants_append)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
open Crypto.HMACSHA256 (regionSlice)
open AES128GHASH.RV64 (stores_grants)

set_option maxRecDepth 22000
set_option maxHeartbeats 1850000

theorem execute_append (xs ys : List Op) (s : CPU) :
    execute (xs ++ ys) s = execute ys (execute xs s) := by simp only [execute, List.foldl_append]

theorem emit_grants (s : CPU) (off : Addr) (rs : List Reg)
    (safe : ∀ r ∈ rs, r ≠ 31#5)
    (write : ∀ j < 8 * rs.length,
      (Access.write (s.reg 18#5 + off + BitVec.ofNat 64 j) .byte).permitted s.mem = true) :
    DataGrants (emitWords off rs) s := by
  induction rs generalizing s off with
  | nil => trivial
  | cons r rest ih =>
    rw [emitWords, dataGrants_append]
    have lex : (r :: rest).length = rest.length + 1 := rfl
    constructor
    · unfold storeWord
      apply load_grants_lift
      apply stores_grants _ _ _ _ _ _ (by decide) (by decide) (safe r List.mem_cons_self) (by decide)
      intro j inside
      exact write j (by rw [lex]; omega)
    · apply ih _ _ (fun q inside => safe q (List.mem_cons_of_mem _ inside))
      intro j inside
      have ptr := store_word_keeps s r 18#5 off (by decide)
      have offset : 8#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) := by
        conv_rhs => rw [BitVec.ofNat_add]
      rw [ptr]
      simp only [BitVec.add_assoc, offset]
      apply preserves_access
      simpa only [BitVec.add_assoc] using write (8 + j) (by rw [lex]; omega)

theorem coordinate_load_grants (s : CPU) (off : Addr)
    (read : ∀ j < 4, (Access.read (s.reg 2#5 + (off + BitVec.ofNat 64 (8 * j))) .double).permitted s.mem = true) :
    DataGrants (loadCoordinate off) s := by
  let a := execute ((loadCoordinate off).take 1) s
  let b := execute ((loadCoordinate off).take 2) s
  let d := execute ((loadCoordinate off).take 3) s
  have stage (k j : Nat) (first : k ≤ 3) (within : j < 4) :
      (Access.read ((execute ((loadCoordinate off).take k) s).reg 2#5 +
        (off + BitVec.ofNat 64 (8 * j))) .double).permitted (execute ((loadCoordinate off).take k) s).mem = true := by
    have stack : (execute ((loadCoordinate off).take k) s).reg 2#5 = s.reg 2#5 := by
      apply keeps_register
      have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases choices with rfl | rfl | rfl | rfl <;> rfl
    rw [stack]
    exact preserves_access _ _ _ (read j within)
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · change ((Access.read (s.reg 2#5 + off) .double).permitted s.mem && true) = true
    have initial : (Access.read (s.reg 2#5 + (off + 0#64)) .double).permitted s.mem = true := read 0 (by decide)
    rw [BitVec.add_zero] at initial
    exact Bool.and_eq_true_iff.mpr ⟨initial, rfl⟩
  · change ((Access.read (a.reg 2#5 + (off + 8#64)) .double).permitted a.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨stage 1 1 (by decide) (by decide), rfl⟩
  · change ((Access.read (b.reg 2#5 + (off + 16#64)) .double).permitted b.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨stage 2 2 (by decide) (by decide), rfl⟩
  · change ((Access.read (d.reg 2#5 + (off + 24#64)) .double).permitted d.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨stage 3 3 (by decide) (by decide), rfl⟩

def emitCoordinate (off dst : Addr) := loadCoordinate off ++ storeCoordinate dst
def endCode : List Op := [scalar (.addi 10 0 0) 2]
def serializeCode := (emitCoordinate 96 0 ++ emitCoordinate 128 32) ++ endCode

theorem serialize_checked : Crypto.RISCV64.Linked.checkFragment (imagesAt 0) .main 52 serializeCode = true := by
  decide +kernel

end Crypto.Secp256k1.Decompress.RISCV64
