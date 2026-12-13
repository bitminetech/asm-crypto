import Proofs.BlsG2Compress.RISCVAfterSign
import Proofs.BlsG2Compress.RISCVTrace

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure BodyResult {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  cursor : Cursor base c.cpu s 100
  mask : s.reg 19#5 = if (Crypto.BlsG2Affine.decode (point c.cpu)).isInfinity then 192#64 else 128#64
  sign : s.mem.read64 (signArea c.cpu).base = signOf c.cpu
  high : (readLimbs s.mem (Coefficient.high.destination c.cpu).base).bytes.toList = Coefficient.high.encoding c.cpu
  low : (readLimbs s.mem (Coefficient.low.destination c.cpu).base).bytes.toList = Coefficient.low.encoding c.cpu
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (affineEntry c.cpu).mem.cells p
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), s.reg r = c.cpu.reg r
  unchanged : ∀ p, ¬(scope base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

private theorem fixed_head (s : CPU) (r : Reg) (fixed : r ∈ ([3#5, 4#5] : List Reg)) :
    (headEnd s).reg r = s.reg r := by
  have holds : ∀ r ∈ ([3#5, 4#5] : List Reg),
      (∀ op ∈ capture, op.registerTarget ≠ some r) ∧ (∀ op ∈ scanStart, op.registerTarget ≠ some r) ∧
      (∀ op ∈ scanCode 12, op.registerTarget ≠ some r) ∧ (∀ op ∈ mark, op.registerTarget ≠ some r) := by
    decide +kernel
  obtain ⟨a, b, d, e⟩ := holds r fixed
  have scanShape : scanned (scanReady (captured s)) =
      Crypto.AES128CTR.RISCV64.runDecoded (scanCode 12) (scanReady (captured s)) := by
    change Crypto.Poly1305.RISCV64.execute (loopCode 12) (scanReady (captured s)) =
      Crypto.BlsG2Compress.RISCV64.execute ((loopCode 12).map Op.core) (scanReady (captured s))
    rw [Crypto.BlsG2Compress.RISCV64.lift_execute]
  change (Crypto.AES128CTR.RISCV64.runDecoded mark (scanned (scanReady (captured s)))).reg r = s.reg r
  rw [run_keeps_register _ _ _ e, scanShape, run_keeps_register _ _ _ d]
  change (Crypto.AES128CTR.RISCV64.runDecoded scanStart (Crypto.AES128CTR.RISCV64.runDecoded capture s)).reg r = s.reg r
  rw [run_keeps_register _ _ _ b, run_keeps_register _ _ _ a]

theorem saved_on_entry {base : Addr} (c : Invocation base) (i : Fin 13) :
    (affineEntry c.cpu).mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * Fin.val i)) =
      c.cpu.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register := by
  rw [(affine_entered c).memory, head_memory, (capture_effect c.cpu).memory]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

private theorem origin_frame {base : Addr} (c : Invocation base) (p : Addr)
    (away : ¬(scope base c.cpu).exclusive p) : (affineEntry c.cpu).mem.cells p = c.cpu.mem.cells p := by
  rw [(affine_entered c).memory, head_memory, (capture_effect c.cpu).memory]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  apply Nat.le_of_not_gt
  intro inside
  have valid : (savedArea c.cpu).Valid :=
    regionSlice_valid _ 1856 104 (frame_valid c) (by decide : 1856+104 ≤ 1968)
  have located : (savedArea c.cpu).Contains p := by
    have baseEq := congrArg Region.base (saved_area_eq c.cpu)
    have atOff := caller_region_contains_offset (savedArea c.cpu) valid (p - savedBase c.cpu).toNat
      (by change (p - savedBase c.cpu).toNat < 104; omega)
    rw [baseEq] at atOff
    change (savedArea c.cpu).Contains (savedBase c.cpu + BitVec.ofNat 64 (p - savedBase c.cpu).toNat) at atOff
    rwa [address_reconstruct] at atOff
  exact away (.inr (regionSlice_inside _ 1856 104 (frame_valid c)
    (by decide : 1856+104 ≤ 1968) p located))

private theorem sign_keeps_bytes {base : Addr} (c : Invocation base) {s t : CPU} (sign : SignResult c s t)
    (i : Coefficient) :
    readLimbs t.mem (i.destination c.cpu).base = readLimbs s.mem (i.destination c.cpu).base := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ _ _ c.outputWindow.extent i.output_bounds)
  intro p held
  have dst := c.stackOutput p
  exact sign.unchanged p (fun h => dst ⟨sign_work_inside c p h,i.destination_inside c p held⟩)
    (fun h => dst ⟨sign_output_inside c p h,i.destination_inside c p held⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem body_result {base : Addr} (c : Invocation base) {s h l t : CPU} (affine : AfterAffine base c.cpu s)
    (high : AfterBytes .high base c.cpu s h) (low : AfterBytes .low base c.cpu h l)
    (sign : SignResult c l t) : BodyResult c t := by
  refine ⟨sign.cursor, sign.mask.trans (low.mask.trans (high.mask.trans (affine.mask.trans (head_mask c)))),
    sign.sign, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sign_keeps_bytes c sign .high, low.keeps_high]
    exact high.encoding
  · rw [sign_keeps_bytes c sign .low]
    exact low.encoding
  · intro p saved
    have work : ¬(signWork c.cpu).Contains p := fun h =>
      regionSlices_disjoint _ 1120 528 1856 104 (frame_valid c) (by decide)
        (by decide : 1856+104 ≤ 1968) p ⟨h,saved⟩
    have slot : ¬(signArea c.cpu).Contains p := fun h =>
      regionSlices_disjoint _ 1840 8 1856 104 (frame_valid c) (by decide)
        (by decide : 1856+104 ≤ 1968) p ⟨h,saved⟩
    have core : ¬(regionSlice (frame c.cpu) 0 1840).Contains p := fun h =>
      regionSlices_disjoint _ 0 1840 1856 104 (frame_valid c) (by decide)
        (by decide : 1856+104 ≤ 1968) p ⟨h,saved⟩
    exact (sign.unchanged p work slot).trans
      ((low.keeps_stack_slice 1856 104 (by decide) (by decide) p saved).trans
        ((high.keeps_stack_slice 1856 104 (by decide) (by decide) p saved).trans (affine.unchanged p core)))
  · intro r held
    have origin := (outer_call_fixed .affine (headEnd c.cpu) r held).trans (fixed_head c.cpu r held)
    exact (sign.fixed r held).trans ((low.fixed r held).trans ((high.fixed r held).trans
      ((affine.fixed r held).trans origin)))
  · intro p outside
    have frameAway : ¬(frame c.cpu).Contains p := fun h => outside (.inr h)
    have outputAway : ¬(output c.cpu).Contains p := fun h => outside (.inl h)
    have workAway : ¬(signWork c.cpu).Contains p := fun h => frameAway (sign_work_inside c p h)
    have slotAway : ¬(signArea c.cpu).Contains p := fun h => frameAway (sign_output_inside c p h)
    have coreAway : ¬(regionSlice (frame c.cpu) 0 1840).Contains p := fun h => frameAway
      (regionSlice_inside _ 0 1840 (frame_valid c) (by decide : 0+1840 ≤ 1968) p h)
    have leafAway : ¬(leafStack c.cpu).Contains p := fun h => frameAway (leaf_stack_inside c p h)
    exact (sign.unchanged p workAway slotAway).trans ((low.unchanged p
      (fun h => outputAway (Coefficient.low.destination_inside c p h)) leafAway).trans ((high.unchanged p
      (fun h => outputAway (Coefficient.high.destination_inside c p h)) leafAway).trans ((affine.unchanged p coreAway).trans
      (origin_frame c p outside))))

end Crypto.BlsG2Compress.RISCV64
