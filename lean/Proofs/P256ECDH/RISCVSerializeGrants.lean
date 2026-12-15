import Proofs.P256ECDH.RISCVSerializeResult
import Proofs.AES128GHASH.RISCV64.FinishReplay

namespace Crypto.P256.ECDH.RISCV64

open Crypto.P256.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU Reg Access Width)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants dataGrants_append)
open Crypto.P256.PointAdd.RISCV64 (read64_granted)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_write)
open Crypto.HMACSHA256 (regionSlice)
open AES128GHASH.RV64 (stores_grants)

set_option maxRecDepth 22000
set_option maxHeartbeats 1850000

private theorem execute_append (xs ys : List Op) (s : CPU) :
    execute (xs ++ ys) s = execute ys (execute xs s) := by simp only [execute, List.foldl_append]

private theorem emit_grants (s : CPU) (off : Addr) (rs : List Reg)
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

private theorem coordinate_load_grants (s : CPU) (off : Addr)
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

theorem serialize_replay {base : Addr} {s t : CPU} {xy : Nat × Nat} {events : List (List Access)}
    [Prefix s] (c : Invocation base s) (ready : AffineReady base s t xy) (front : Replay (imagesAt base) s events t) :
    Replay (imagesAt base) t (observations successCode t) (serialized t) := by
  have xPtr : (loadedX t).reg 18#5 = s.reg 12#5 :=
    (coordinate_loaded t 224).output.trans ready.pointer
  have allows (stages : List Op) (j : Nat) (within : j < 32) :
      (Access.write (s.reg 12#5 + BitVec.ofNat 64 j) .byte).permitted (execute stages t).mem = true := by
    apply preserves_access
    apply front.keeps_access
    have right := caller_region_write s.mem (output s) c.outputWrite.valid c.outputWrite.write j 1 (by
      change j + 1 ≤ 32
      omega)
    simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using right
  have wordRead (stages : List Op) (off : Nat) (aligned : off % 8 = 0) (within : off + 32 ≤ 400)
      (stack : (execute stages t).reg 2#5 = t.reg 2#5) :
      DataGrants (loadCoordinate (BitVec.ofNat 64 off)) (execute stages t) := by
    apply coordinate_load_grants
    intro j bound
    have address : t.reg 2#5 + BitVec.ofNat 64 (off + 8 * j) =
        (frame s).base + BitVec.ofNat 64 (992 + (off + 8 * j)) := (local_base ready.sp (off + 8 * j)).symm
    rw [stack, ← BitVec.ofNat_add, address]
    apply preserves_access
    apply front.keeps_access
    exact read64_granted s.mem (frame s) c.memoryRead c.frame_aligned _ (by omega) (by
      change 992 + (off + 8 * j) + 8 ≤ 1392
      omega)
  have allowX : DataGrants (loadCoordinate 224) t :=
    wordRead [] 224 (by decide) (by decide) rfl
  have coordWrite (ops : List Op) (off : Nat) (within : off + 32 ≤ 32)
      (ptr : (execute ops t).reg 18#5 = s.reg 12#5) :
      DataGrants (storeCoordinate (BitVec.ofNat 64 off)) (execute ops t) := by
    rw [coordinate_as_words]
    apply emit_grants _ _ _ (by decide +kernel)
    intro i fits
    rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    change i < 32 at fits
    exact allows ops (off + i) (by omega)
  have emitXGrant : DataGrants (storeCoordinate 0) (loadedX t) :=
    coordWrite (loadCoordinate 224) 0 (by decide) xPtr
  have grants : DataGrants successCode t := by
    simp only [successCode,dataGrants_append,execute_append]
    exact ⟨⟨allowX,emitXGrant⟩,⟨rfl,trivial⟩⟩
  rw [← serialize_native_shape]
  exact fragment_replay (output_checked base) ready.pc (front.keeps_code c.loaded)
    (front.keeps_exec (c.executable .main)) grants

end Crypto.P256.ECDH.RISCV64
