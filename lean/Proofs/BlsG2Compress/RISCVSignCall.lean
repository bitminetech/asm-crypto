import Proofs.BlsG2Compress.RISCVSignGeometry

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_scope restricted_read restricted_write
  restricted_exec restricted_read8 restricted_read64)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)

local notation "Sign" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.Invocation
local notation "signScope" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.scope
local notation "source" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.inputRegion
local notation "dest" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.outputRegion
local notation "work" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.stackRegion
local notation "signPool" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.constantPool
local notation "signChildPool" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.childPool
local notation "component" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.coefficient

private theorem sign_stack_output {base : Addr} (c : Invocation base) :
    (signWork c.cpu).Disjoint (signArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide : 1120+528 ≤ 1840)
    (by decide : 1840+8 ≤ 1968)

private theorem sign_input_separated {base : Addr} {c : Invocation base} {s : CPU}
    (geo : SignGeometry c s) (p : Addr) (held : (source s).Contains p) :
    ¬(signScope (Callee.signBit.base base) s).exclusive p := by
  change (dest s).Contains p ∨ (work s).Contains p → False
  rw [geo.input] at held
  rw [geo.output, geo.stack]
  intro write
  rcases write with out | stack
  · exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 1744+96 ≤ 1840) (by decide : 1840+8 ≤ 1968) p ⟨held, out⟩
  · exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 1120+528 ≤ 1744) (by decide : 1744+96 ≤ 1968) p ⟨stack, held⟩

private theorem sign_align {base : Addr} {c : Invocation base} {s : CPU}
    (geo : SignGeometry c s) (offset : BitVec 64) (multiple : offset.toNat % 8 = 0) :
    ((c.cpu.reg 2#5 - 320#64) + offset).toNat % 8 = 0 := by
  have room := c.stackAvailable
  have original := c.alignedStack
  have ends : (s.reg 2#5).toNat + 320 = (c.cpu.reg 2#5).toNat := by
    rw [geo.sp]
    exact frame_base_end _ 320 (by omega)
  have aligned : (s.reg 2#5).toNat % 8 = 0 := by omega
  rw [← geo.sp, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, aligned, multiple]

private theorem sign_canonical {base : Addr} {c : Invocation base} {s : CPU}
    (geo : SignGeometry c s) (canonical : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY c.cpu).base)) :
    (readLimbs s.mem (component s false).base).value < Crypto.BlsFpNeg.modulus ∧
      (readLimbs s.mem (component s true).base).value < Crypto.BlsFpNeg.modulus := by
  have low : Crypto.BlsFpNeg.Valid (readLimbs s.mem (affineY c.cpu).base).bytes := canonical.1
  have high : Crypto.BlsFpNeg.Valid (readLimbs s.mem ((affineY c.cpu).base + 48#64)).bytes := canonical.2
  change (readLimbs s.mem ((source s).base + 0#64)).value < _ ∧
    (readLimbs s.mem ((source s).base + 48#64)).value < _
  rw [geo.input, BitVec.add_zero]
  exact ⟨by simpa only [Crypto.BlsFpNeg.Valid, ofLE_words] using low,
    by simpa only [Crypto.BlsFpNeg.Valid, ofLE_words] using high⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
noncomputable def signInvocation {base : Addr} {c : Invocation base} {s : CPU}
    (geo : SignGeometry c s) (ctx : Context c s)
    (canonical : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY c.cpu).base)) :
    Sign (Callee.signBit.base base) := by
  let address := Callee.signBit.base base
  let grants := signScope address s
  let cpu := view grants s
  have memory := constants_stable c ctx
  have pool : signChildPool address = modulusArea base := signBit_pool base
  have reduced := sign_canonical geo canonical
  have codeHeld (i : Crypto.BlsFp2SignBit.RISCV64.StandardCall.Image) (offset : Nat)
      (fits : offset < byteLength i.bytes + 2) :
      grants.protected (i.address address + BitVec.ofNat 64 offset) :=
    .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode (.sign i)) offset fits⟩)
  have readOne (p : Addr) (held : grants.protected p) (allow : s.mem.canRead p 1 = true) :
      cpu.mem.canRead p 1 = true := by
    rw [view_mem, restricted_read (fun i hi => by
      have zero : i = 0 := by omega
      simpa [zero] using held)]
    exact allow
  have writeOne (p : Addr) (held : grants.exclusive p) (allow : s.mem.canWrite p 1 = true) :
      cpu.mem.canWrite p 1 = true := by
    rw [view_mem, restricted_write (fun i hi => by
      have zero : i = 0 := by omega
      simpa [zero] using held)]
    exact allow
  have room := c.stackAvailable
  have aligned := c.alignedStack
  have stackEnd : (s.reg 2#5).toNat + 320 = (c.cpu.reg 2#5).toNat := by
    rw [geo.sp]
    exact frame_base_end _ 320 (by omega)
  refine {
    cpu := cpu
    pc := geo.pc
    images := ?_
    imageValid := fun i => c.validCode (.sign i)
    executable := ?_
    imageAlign := fun i => c.codeAligned (.sign i)
    stackAlign := by change (s.reg 2#5).toNat % 16 = 0; omega
    returnAlign := by change (s.reg 1#5).toNat % 2 = 0; rw [geo.returnAddress]; exact leaf_return_aligned c .signBit
    outputAlign := ?_
    inputAlign := ?_
    constantsAlign := memory.signWindow.aligned
    childConstantsAlign := pool.symm ▸ memory.modulus.aligned
    stackRoom := by change 528 ≤ (s.reg 2#5).toNat; omega
    stackValid := geo.stack.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by decide : 1120+528 ≤ 1968)
    inputValid := geo.input.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by decide : 1744+96 ≤ 1968)
    outputValid := geo.output.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by decide : 1840+8 ≤ 1968)
    constantsValid := memory.signWindow.extent
    childConstantsValid := pool.symm ▸ memory.modulus.extent
    stackOutput := geo.stack.symm ▸ geo.output.symm ▸ sign_stack_output c
    scopeSeparated := ?_
    readInput := ?_
    readConstants := ?_
    readChildConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    lowCanonical := ?_
    highCanonical := ?_
    constants := by rw [view_mem, read_limbs_view]; exact memory.signModulus
    inverse := by rw [view_mem, restricted_read64]; exact memory.signInverse
    childConstants := ?_
    childInverse := ?_
    permissions := restricted_scope grants s.mem }
  · intro i offset fits
    change UInt8.ofBitVec ((Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem).read8
      (i.address address + BitVec.ofNat 64 offset)) = _
    rw [restricted_read8]
    exact ctx.loaded (.sign i) offset fits
  · intro i
    rw [view_mem, restricted_exec (codeHeld i)]
    exact ctx.executable (.sign i)
  · change (dest s).base.toNat % 8 = 0
    rw [geo.output, sign_area_eq]
    exact sign_align geo 192#64 (by decide)
  · change (source s).base.toNat % 8 = 0
    rw [geo.input, affine_y_eq]
    exact sign_align geo 96#64 (by decide)
  · intro p held written
    change grants.shared p at held
    change grants.exclusive p at written
    rcases held with ⟨i, code⟩ | literal | src | child
    · exact c.noCodeWrite p (sign_exclusive geo p written) ⟨.sign i, code⟩
    · exact c.noConstantWrite p (sign_exclusive geo p written) (.inr (.inr (.inl literal)))
    · exact sign_input_separated geo p src written
    · exact c.noConstantWrite p (sign_exclusive geo p written) (.inr (.inr (.inr child)))
  · intro p h
    exact readOne p (.inl (.inr (.inr (.inl h)))) (ctx.canRead p (c.readFrame p (sign_input_inside c p (geo.input ▸ h))))
  · intro p h
    exact readOne p (.inl (.inr (.inl h))) (ctx.canRead p (c.readConstants p (.inr (.inr (.inl h)))))
  · intro p h
    exact readOne p (.inl (.inr (.inr (.inr h)))) (ctx.canRead p (c.readConstants p (.inr (.inr (.inr h)))))
  · intro p h
    exact readOne p (.inr (.inr h)) (ctx.canRead p (c.readFrame p (sign_work_inside c p (geo.stack ▸ h))))
  · intro p h
    exact writeOne p (.inr h) (ctx.canWrite p (c.writeFrame p (sign_work_inside c p (geo.stack ▸ h))))
  · intro p h
    exact writeOne p (.inl h) (ctx.canWrite p (c.writeFrame p (sign_output_inside c p (geo.output ▸ h))))
  · change (readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (component s false).base).value < _
    rw [read_limbs_view]
    exact reduced.1
  · change (readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (component s true).base).value < _
    rw [read_limbs_view]
    exact reduced.2
  · change readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (signChildPool address).base = _
    rw [read_limbs_view, pool]
    exact memory.modulusValue
  · rw [view_mem, restricted_read64, pool]
    exact memory.inverseValue

theorem signInvocation_cpu {base : Addr} {c : Invocation base} {s : CPU}
    (geo : SignGeometry c s) (ctx : Context c s)
    (canonical : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY c.cpu).base)) :
    (signInvocation geo ctx canonical).cpu = view (signScope (Callee.signBit.base base) s) s := rfl

end Crypto.BlsG2Compress.RISCV64
