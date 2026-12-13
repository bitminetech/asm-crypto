import Proofs.BlsG2Compress.RISCVBody
import Proofs.BlsG2Compress.OutputMemory

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside caller_region_contains_offset)
open Crypto.BlsG2Compress (outputBytes output_halves)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

private theorem set_flags (original : UInt8) (infinity sign : Bool) :
    (original.toBitVec.zeroExtend 64 ||| (if infinity then 192#64 else 128#64) |||
      (BitVec.ofNat 64 sign.toNat <<< 5)).setWidth 8 = (original ||| flags infinity sign).toBitVec := by
  cases infinity <;> cases sign <;>
    simp only [flags, UInt8.toBitVec_or, Bool.toNat, Bool.false_eq_true, ↓reduceIte] <;> bv_kernel

theorem output_affine {base : Addr} (c : Invocation base) {s : CPU} (body : BodyResult c s) :
    outputBytes s.mem (output c.cpu).base = quadraticBytes (Crypto.BlsG2Affine.decode (point c.cpu)).toAffine.1 := by
  have hiAddr : (Coefficient.high.destination c.cpu).base = (output c.cpu).base := by
    change (output c.cpu).base + 0#64 = _
    rw [BitVec.add_zero]
  have lowAddr : (Coefficient.low.destination c.cpu).base = (output c.cpu).base + 48#64 := rfl
  have hi := Vector.toList_inj.mp body.high
  have low := Vector.toList_inj.mp body.low
  rw [hiAddr] at hi
  rw [lowAddr] at low
  change (Crypto.BlsFpNeg.ARM64.readWords s.mem (output c.cpu).base).bytes = _ at hi
  change (Crypto.BlsFpNeg.ARM64.readWords s.mem ((output c.cpu).base + 48#64)).bytes = _ at low
  rw [output_halves, hi, low, quadratic_order]

theorem output_byte {base : Addr} (c : Invocation base) {s : CPU} (body : BodyResult c s) :
    let p := Crypto.BlsG2Affine.decode (point c.cpu)
    outputByte s = ((quadraticBytes p.toAffine.1)[0] ||| flags p.isInfinity
      (EthLib.Cryptography.Bls.Fp2.signBit p.toAffine.2)).toBitVec := by
  have byte := congrArg (fun v : Vector UInt8 96 => v[0]) (output_affine c body)
  simp only [outputBytes, Vector.getElem_ofFn] at byte
  change UInt8.ofBitVec (s.mem.read8 ((output c.cpu).base + 0#64)) = _ at byte
  rw [BitVec.add_zero] at byte
  have address : s.reg 2#5 + 192#64 = (signArea c.cpu).base := by rw [body.cursor.stack, sign_area_eq]
  have octet := congrArg UInt8.toBitVec byte
  change s.mem.read8 (output c.cpu).base = _ at octet
  unfold outputByte
  rw [body.cursor.output, octet, address, body.sign, body.mask]
  exact set_flags _ _ _

set_option maxRecDepth 19000 in
set_option maxHeartbeats 5500000 in
theorem emitted_encoding {base : Addr} (c : Invocation base) {s : CPU} (body : BodyResult c s) :
    outputBytes (emitted s).mem (output c.cpu).base = reference (point c.cpu) := by
  rw [← native_reference (point c.cpu)]
  apply Vector.ext
  intro i bound
  rw [outputBytes, Vector.getElem_ofFn, (emit_effect s).memory, body.cursor.output, read8_write8]
  by_cases first : i = 0
  · subst i
    simp [encode, output_byte c body]
  · have away : (output c.cpu).base + BitVec.ofNat 64 i ≠ (output c.cpu).base := by
      intro eq
      have zero : BitVec.ofNat 64 i = 0#64 := by bv_omega
      have n := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)] at n
      exact first n
    rw [if_neg away]
    have before := congrArg (fun bytes : Vector UInt8 96 => bytes[i]) (output_affine c body)
    simp only [outputBytes, Vector.getElem_ofFn] at before
    rw [before]
    simp [encode, Vector.getElem_set, Ne.symm first]

private theorem output_base {base : Addr} (c : Invocation base) : (output c.cpu).Contains (output c.cpu).base :=
  ⟨by omega, by change (output c.cpu).base.toNat < (output c.cpu).base.toNat + 96; omega⟩

attribute [local irreducible] emitted affineEntry returned

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
private theorem saved_after_emit {base : Addr} (c : Invocation base) {s : CPU} (body : BodyResult c s)
    (i : Fin 13) : (emitted s).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * Fin.val i)) =
      c.cpu.reg (frameSlot i.val).register := by
  refine (read64_eq_of_cells (m := (emitted s).mem) (n := (affineEntry c.cpu).mem)
    (savedBase c.cpu + BitVec.ofNat 64 (8 * Fin.val i)) ?_).trans (saved_on_entry c i)
  intro j
  let p := savedBase c.cpu + BitVec.ofNat 64 (8 * Fin.val i) + BitVec.ofNat 64 j.val
  have held : (savedArea c.cpu).Contains p := by
    change (savedArea c.cpu).Contains (savedBase c.cpu + BitVec.ofNat 64 (8 * Fin.val i) + BitVec.ofNat 64 j.val)
    have extent := regionSlice_valid _ 1856 104 (frame_valid c) (by decide : 1856+104 ≤ 1968)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← show (savedArea c.cpu).base = savedBase c.cpu from congrArg Region.base (saved_area_eq c.cpu)]
    exact caller_region_contains_offset _ extent _ (by
      change 8 * Fin.val i + j.val < 104
      have := i.isLt
      have := j.isLt
      omega)
  have frame := regionSlice_inside _ 1856 104 (frame_valid c) (by decide : 1856+104 ≤ 1968) p held
  have different : p ≠ (output c.cpu).base := fun h =>
    c.stackOutput p ⟨frame, h.symm ▸ output_base c⟩
  change (emitted s).mem.cells p = (affineEntry c.cpu).mem.cells p
  rw [(emit_effect s).memory, body.cursor.output, cells_write8_outside _ _ _ _ different]
  exact body.saved p held

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  bytes : outputBytes out.mem (output c.cpu).base = reference (point c.cpu)
  status : out.reg 10#5 = 0#64
  pc : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  fixed : ∀ r ∈ ([3#5,4#5] : List Reg), out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

def tailEvents (s : CPU) := observations emit s ++ observations finish (emitted s)

set_option maxRecDepth 17500 in
set_option maxHeartbeats 5500000 in
theorem serial_tail {base : Addr} (c : Invocation base) {s : CPU} (body : BodyResult c s) (ctx : Context c s) :
    Replay riscvInstructions base s (tailEvents s) (returned (emitted s)) ∧ Result c (returned (emitted s)) := by
  have mark := emit_effect s
  have run := emit_native c body.cursor ctx
  have pc : (emitted s).pc = base + 120#64 := by rw [mark.pc, body.cursor.pc, BitVec.add_assoc]; rfl
  have sp : (emitted s).reg 2#5 = c.cpu.reg 2#5 - 320#64 := mark.stack.trans body.cursor.stack
  have ended := finish_effect c (s := emitted s) sp (fun i => saved_after_emit c body i)
  refine ⟨replay_append run (finish_native c pc sp (ctx.advance run)),
    ⟨?_,ended.status,ended.pc,ended.stack,ended.saved,?_,?_⟩⟩
  · rw [ended.memory]
    exact emitted_encoding c body
  · intro r held
    exact (ended.fixed r held).trans ((mark.fixed r held).trans (body.fixed r held))
  · intro p _ away
    have different : p ≠ (output c.cpu).base := fun h => away (.inl (h.symm ▸ output_base c))
    rw [ended.memory, mark.memory, body.cursor.output, cells_write8_outside _ _ _ _ different]
    exact body.unchanged p away

theorem tail_public {base : Addr} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {s t : CPU} (x : BodyResult a s) (y : BodyResult b t) : tailEvents s = tailEvents t := by
  have pc : s.pc = t.pc := x.cursor.pc.trans y.cursor.pc.symm
  have stack : s.reg 2#5 = t.reg 2#5 := by rw [x.cursor.stack,y.cursor.stack,same.stack]
  have dst : s.reg 18#5 = t.reg 18#5 := by rw [x.cursor.output,y.cursor.output,same.output]
  have nextPC : (emitted s).pc = (emitted t).pc := by rw [(emit_effect s).pc,(emit_effect t).pc,pc]
  have nextSP : (emitted s).reg 2#5 = (emitted t).reg 2#5 := by rw [(emit_effect s).stack,(emit_effect t).stack,stack]
  rw [tailEvents,tailEvents,emit_public pc stack dst,finish_public nextPC nextSP]

end Crypto.BlsG2Compress.RISCV64
