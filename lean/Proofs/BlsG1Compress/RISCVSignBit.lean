import Proofs.BlsG1Compress.RISCVLeafMemory

namespace Crypto.BlsG1Compress.RISCV64

set_option maxRecDepth 20000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_scope restricted_read
  restricted_write restricted_read8 restricted_read64 restricted_exec)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

local notation "Sign" => Crypto.BlsFpSignBit.RISCV64.StandardCall.Invocation
local notation "signScope" => Crypto.BlsFpSignBit.RISCV64.StandardCall.scope
local notation "signImage" => Crypto.BlsFpSignBit.RISCV64.StandardCall.Image
local notation "signCode" => Crypto.BlsFpSignBit.RISCV64.StandardCall.imageRegion
local notation "signInput" => Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion
local notation "signOutput" => Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion
local notation "signStack" => Crypto.BlsFpSignBit.RISCV64.StandardCall.stackRegion
local notation "signPool" => Crypto.BlsFpSignBit.RISCV64.StandardCall.childConstantsRegion

structure SignEntry {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = Callee.signBit.base base
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 224#64
  link : s.reg 1#5 = Callee.signBit.resume base
  input : signInput s = affineY c.cpu
  output : signOutput s = signArea c.cpu
  canonical : (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus

def signEntry (s : CPU) : CPU := entered .signBit s

theorem sign_entered {base : Addr} {c : Invocation base} {s : CPU} (cur : Cursor base c.cpu s 82)
    (reduced : (readLimbs s.mem (affineY c.cpu).base).value < Crypto.BlsFpNeg.modulus) :
    SignEntry c (signEntry s) := by
  have enter := enter_effect .signBit base s cur.pc
  refine ⟨enter.pc, enter.stack.trans cur.stack, enter.link, ?_, ?_, ?_⟩
  · change (⟨(signEntry s).reg 10#5, 48⟩ : Region) = _
    rw [signEntry, enter.first]
    change (⟨s.reg 2#5 + 48#64, 48⟩ : Region) = _
    rw [cur.stack, affine_y_eq]
  · change (⟨(signEntry s).reg 11#5, 8⟩ : Region) = _
    rw [signEntry, enter.second]
    change (⟨s.reg 2#5 + 96#64, 8⟩ : Region) = _
    rw [cur.stack, sign_area_eq]
  · rw [signEntry, enter.memory]
    exact reduced

theorem SignEntry.frame {base : Addr} {c : Invocation base} {s : CPU} (enter : SignEntry c s) :
    signStack s = leafStack c.cpu := by
  rw [Crypto.BlsFpSignBit.RISCV64.StandardCall.stackRegion, enter.stack, leafStack, RISCV64.frame,
    Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
  rfl

private theorem sign_input_frame {base : Addr} {c : Invocation base} {s : CPU} (enter : SignEntry c s)
    (p : Addr) (h : (signInput s).Contains p) : (RISCV64.frame c.cpu).Contains p := by
  rw [enter.input] at h
  exact regionSlice_inside _ 1424 48 (frame_valid c) (by change 1424 + 48 ≤ 1600; decide) p h

private theorem sign_output_frame {base : Addr} {c : Invocation base} {s : CPU} (enter : SignEntry c s)
    (p : Addr) (h : (signOutput s).Contains p) : (RISCV64.frame c.cpu).Contains p := by
  rw [enter.output] at h
  exact regionSlice_inside _ 1472 8 (frame_valid c) (by change 1472 + 8 ≤ 1600; decide) p h

private theorem sign_exclusive {base : Addr} {c : Invocation base} {s : CPU} (enter : SignEntry c s)
    (p : Addr) (h : (signScope (Callee.signBit.base base) s).exclusive p) : (scope base c.cpu).exclusive p :=
  .inr (h.elim (sign_output_frame enter p) (fun v => leaf_stack_inside c p (enter.frame ▸ v)))

private theorem sign_pool_member (base : Addr) (p : Addr)
    (h : (signPool (Callee.signBit.base base)).Contains p) : (modulusArea base).Contains p :=
  (signBit_pool base) ▸ h

theorem sign_protected {base : Addr} {c : Invocation base} {s : CPU} (enter : SignEntry c s)
    (p : Addr) (h : (signScope (Callee.signBit.base base) s).protected p) : (scope base c.cpu).protected p := by
  rcases h with (⟨i, code⟩ | literal | pool | ⟨src, _⟩) | write
  · exact .inl (.inl ⟨.signBit i, code⟩)
  · exact .inl (.inr (.inl (.inr (.inr literal))))
  · exact .inl (.inr (.inl (.inl (.inr (.inr (sign_pool_member base p pool))))))
  · exact .inr (.inr (sign_input_frame enter p src))
  · exact .inr (sign_exclusive enter p write)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
noncomputable def signInvocation {base : Addr} {c : Invocation base} {s : CPU}
    (enter : SignEntry c s) (ctx : Context c s) : Sign (Callee.signBit.base base) := by
  let address := Callee.signBit.base base
  let grants := signScope address s
  let cpu := view grants s
  have memory := constants_stable c ctx
  have pool : signPool address = modulusArea base := signBit_pool base
  have separated : (signOutput s).Disjoint (signInput s) := by
    intro p hit
    have src := hit.2
    have dst := hit.1
    rw [enter.input] at src
    rw [enter.output] at dst
    exact regionSlices_disjoint _ 1424 48 1472 8 (frame_valid c) (by decide)
      (by change 1472 + 8 ≤ 1600; decide) p ⟨src, dst⟩
  have codeHeld (i : signImage) (off : Nat) (fit : off < byteLength i.bytes + 2) :
      grants.protected (i.address address + BitVec.ofNat 64 off) :=
    .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode (.signBit i)) off fit⟩)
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
  have available := c.stackAvailable
  have stackEnd : (s.reg 2#5).toNat + 224 = (c.cpu.reg 2#5).toNat := by
    rw [enter.stack]
    exact frame_base_end _ 224 (by omega)
  have stackAlign := c.alignedStack
  refine {
    cpu := cpu
    pc := enter.pc
    images := ?_
    imageValid := fun i => c.validCode (.signBit i)
    executable := ?_
    imageAlign := fun i => c.codeAligned (.signBit i)
    stackAlign := by change (s.reg 2#5).toNat % 16 = 0; omega
    returnAlign := by change (s.reg 1#5).toNat % 2 = 0; rw [enter.link]; exact leaf_return_aligned c .signBit
    outputAlign := ?_
    inputAlign := ?_
    constantsAlign := c.signWindow.aligned
    childConstantsAlign := pool.symm ▸ memory.modulus.aligned
    stackRoom := by change 400 ≤ (s.reg 2#5).toNat; omega
    stackValid := ?_
    inputValid := ?_
    outputValid := ?_
    constantsValid := c.signWindow.extent
    childConstantsValid := pool.symm ▸ memory.modulus.extent
    stackInput := ?_
    stackOutput := ?_
    outputInput := separated
    scopeSeparated := ?_
    readChildConstants := ?_
    readInput := ?_
    readConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    inputCanonical := ?_
    constants := ?_
    inverse := ?_
    childConstants := ?_
    childInverse := ?_ }
  · intro i off fit
    change UInt8.ofBitVec ((Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem).read8
      (i.address address + BitVec.ofNat 64 off)) = _
    rw [restricted_read8]
    exact ctx.loaded (.signBit i) off fit
  · intro i
    rw [view_mem, restricted_exec (codeHeld i)]
    exact ctx.executable (.signBit i)
  · change (signOutput s).base.toNat % 8 = 0
    rw [enter.output, sign_area_eq, ← enter.stack]
    change (s.reg 2#5 + 96#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod]
    change ((s.reg 2#5).toNat % 8 + 0) % 8 = 0
    omega
  · change (signInput s).base.toNat % 8 = 0
    rw [enter.input, affine_y_eq, ← enter.stack]
    change (s.reg 2#5 + 48#64).toNat % 8 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod]
    change ((s.reg 2#5).toNat % 8 + 0) % 8 = 0
    omega
  · change (signStack s).Valid
    rw [enter.frame]
    exact regionSlice_valid _ 976 400 (frame_valid c) (by change 976 + 400 ≤ 1600; decide)
  · change (signInput s).Valid
    rw [enter.input]
    exact regionSlice_valid _ 1424 48 (frame_valid c) (by change 1424 + 48 ≤ 1600; decide)
  · change (signOutput s).Valid
    rw [enter.output]
    exact regionSlice_valid _ 1472 8 (frame_valid c) (by change 1472 + 8 ≤ 1600; decide)
  · change (signStack s).Disjoint (signInput s)
    rw [enter.frame, enter.input]
    exact regionSlices_disjoint _ 976 400 1424 48 (frame_valid c) (by decide)
      (by change 1424 + 48 ≤ 1600; decide)
  · change (signStack s).Disjoint (signOutput s)
    rw [enter.frame, enter.output]
    exact regionSlices_disjoint _ 976 400 1472 8 (frame_valid c) (by decide)
      (by change 1472 + 8 ≤ 1600; decide)
  · intro p readonly write
    rcases readonly with ⟨i, code⟩ | lit | child | ⟨input, notOut⟩
    · exact c.noCodeWrite p (sign_exclusive enter p write) ⟨.signBit i, code⟩
    · exact c.noConstantWrite p (sign_exclusive enter p write) (.inr (.inr lit))
    · exact c.noConstantWrite p (sign_exclusive enter p write) (.inl (.inr (.inr (sign_pool_member base p child))))
    · rcases write with out | stk
      · exact notOut out
      · change (signStack s).Contains p at stk
        change (signInput s).Contains p at input
        rw [enter.frame] at stk
        rw [enter.input] at input
        exact regionSlices_disjoint _ 976 400 1424 48 (frame_valid c) (by decide)
          (by change 1424 + 48 ≤ 1600; decide) p ⟨stk, input⟩
  · intro p h
    exact readOne p (.inl (.inr (.inr (.inl h))))
      (ctx.canRead p (c.readConstants p (.inl (.inr (.inr (sign_pool_member base p h))))))
  · intro p h
    exact readOne p (.inl (.inr (.inr (.inr ⟨h, fun w => separated p ⟨w, h⟩⟩))))
      (ctx.canRead p (c.readFrame p (sign_input_frame enter p h)))
  · intro p h
    exact readOne p (.inl (.inr (.inl h))) (ctx.canRead p (c.readConstants p (.inr (.inr h))))
  · intro p h
    exact readOne p (.inr (.inr h)) (ctx.canRead p (c.readFrame p (leaf_stack_inside c p (enter.frame ▸ h))))
  · intro p h
    exact writeOne p (.inr h) (ctx.canWrite p (c.writeFrame p (leaf_stack_inside c p (enter.frame ▸ h))))
  · intro p h
    exact writeOne p (.inl h) (ctx.canWrite p (c.writeFrame p (sign_output_frame enter p h)))
  · change (readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (signInput s).base).value < _
    rw [read_limbs_view, enter.input]
    exact enter.canonical
  · change readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (signLiteral base).base = _
    rw [read_limbs_view, ← c.signModulus]
    have extent := c.signWindow.extent
    change (signLiteral base).base.toNat + 56 ≤ 2^64 at extent
    apply Crypto.BlsFp2Mul.read_field_agree _ (show (⟨(signLiteral base).base, 48⟩ : Region).Valid by
      change (signLiteral base).base.toNat + 48 ≤ 2^64
      omega)
    intro p h
    apply ctx.constants p ∘ Or.inr ∘ Or.inr
    have upper := h.2
    change p.toNat < (signLiteral base).base.toNat + 48 at upper
    exact ⟨h.1, by change p.toNat < (signLiteral base).base.toNat + 56; omega⟩
  · change (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem).read64 ((signLiteral base).base + 48#64) = _
    rw [restricted_read64, ← c.signInverse]
    apply read64_eq_of_cells
    intro i
    apply ctx.constants _ ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.signWindow.extent _ (by change 48 + i.val < 56; have := i.isLt; omega)
  · change readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (signPool address).base = _
    rw [read_limbs_view, pool]
    exact memory.modulusValue
  · rw [view_mem, restricted_read64, pool]
    exact memory.inverseValue

theorem signInvocation_cpu {base : Addr} {c : Invocation base} {s : CPU}
    (enter : SignEntry c s) (ctx : Context c s) :
    (signInvocation enter ctx).cpu = view (signScope (Callee.signBit.base base) s) s := rfl

end Crypto.BlsG1Compress.RISCV64
