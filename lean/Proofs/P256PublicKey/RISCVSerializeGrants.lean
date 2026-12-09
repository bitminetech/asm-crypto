import Proofs.P256PublicKey.RISCVSerializeResult
import Proofs.AES128GHASH.RISCV64.FinishReplay

namespace Crypto.P256.PublicKey.RISCV64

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
    (c : Invocation base s) (ready : AffineReady base s t xy) (front : Replay (imagesAt base) s events t) :
    Replay (imagesAt base) t (observations successCode t) (serialized t) := by
  have tag := output_tagged t
  have loaded := coordinate_loaded (tagged t) 224
  have emittedStack : (emittedX t).reg 2#5 = t.reg 2#5 := by
    unfold emittedX
    rw [coordinate_as_words, emit_keeps_register _ _ _ _ (by decide : (2#5 : Reg) ≠ 31#5)]
    exact loaded.stack.trans tag.stack
  have xPtr : (loadedX t).reg 18#5 = s.reg 11#5 :=
    loaded.output.trans (tag.output.trans ready.pointer)
  have yPtr : (loadedY t).reg 18#5 = s.reg 11#5 := by
    have emitPtr : (emittedX t).reg 18#5 = (loadedX t).reg 18#5 := by
      unfold emittedX
      rw [coordinate_as_words, emit_keeps_register _ _ _ _ (by decide : (18#5 : Reg) ≠ 31#5)]
    exact (coordinate_loaded (emittedX t) 256).output.trans (emitPtr.trans xPtr)
  have allows (stages : List Op) (j : Nat) (within : j < 65) :
      (Access.write (s.reg 11#5 + BitVec.ofNat 64 j) .byte).permitted (execute stages t).mem = true := by
    apply preserves_access
    apply front.keeps_access
    have right := caller_region_write s.mem (output s) c.outputWrite.valid c.outputWrite.write j 1 (by
      change j + 1 ≤ 65
      omega)
    simpa only [Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using right
  have tagGrant : DataGrants outputTag t := by
    refine ⟨rfl, ?_, trivial⟩
    have allowed := allows (outputTag.take 1) 0 (by decide)
    let after := execute (outputTag.take 1) t
    change ((Access.write (after.reg 18#5 + 0#64) .byte).permitted after.mem && true) = true
    have ptr : after.reg 18#5 = t.reg 18#5 :=
      keeps_register (outputTag.take 1) t 18#5 (by decide +kernel)
    rw [ptr, ready.pointer]
    exact Bool.and_eq_true_iff.mpr ⟨allowed, rfl⟩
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
  have allowX : DataGrants (loadCoordinate 224) (tagged t) :=
    wordRead outputTag 224 (by decide) (by decide) tag.stack
  have allowY : DataGrants (loadCoordinate 256) (emittedX t) := by
    have stateEq : emittedX t = execute (outputTag ++ loadCoordinate 224 ++ storeCoordinate 1) t := by
      simp only [execute_append, emittedX, loadedX, tagged]
    rw [stateEq]
    exact wordRead _ 256 (by decide) (by decide) (stateEq ▸ emittedStack)
  have coordWrite (ops : List Op) (off : Nat) (within : off + 32 ≤ 65)
      (ptr : (execute ops t).reg 18#5 = s.reg 11#5) :
      DataGrants (storeCoordinate (BitVec.ofNat 64 off)) (execute ops t) := by
    rw [coordinate_as_words]
    apply emit_grants _ _ _ (by decide +kernel)
    intro i fits
    rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    change i < 32 at fits
    exact allows ops (off + i) (by omega)
  have emitXGrant : DataGrants (storeCoordinate 1) (loadedX t) := by
    have stateEq : loadedX t = execute (outputTag ++ loadCoordinate 224) t := (execute_append _ _ _).symm
    rw [stateEq]
    exact coordWrite _ 1 (by decide) (stateEq ▸ xPtr)
  have emitYGrant : DataGrants (storeCoordinate 33) (loadedY t) := by
    have stateEq : loadedY t = execute (outputTag ++ loadCoordinate 224 ++ storeCoordinate 1 ++ loadCoordinate 256) t := by
      simp only [execute_append, loadedY, emittedX, loadedX, tagged]
    rw [stateEq]
    exact coordWrite _ 33 (by decide) (stateEq ▸ yPtr)
  have grants : DataGrants successCode t := by
    simp only [successCode, dataGrants_append, execute_append]
    exact ⟨⟨⟨⟨⟨tagGrant, allowX⟩, emitXGrant⟩, allowY⟩, emitYGrant⟩, ⟨rfl, trivial⟩⟩
  rw [← serialize_native_shape]
  exact fragment_replay (output_checked base) ready.pc (front.keeps_code c.loaded)
    (front.keeps_exec (c.executable .main)) grants

end Crypto.P256.PublicKey.RISCV64
