import Proofs.BlsG1Compress.RISCVLeafMemory

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_scope restricted_read
  restricted_write restricted_read8 restricted_read64 restricted_exec)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

local notation "Bytes" => Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation
local notation "byteScope" => Crypto.BlsFpToBytes.RISCV64.StandardCall.scope
local notation "byteImage" => Crypto.BlsFpToBytes.RISCV64.StandardCall.Image
local notation "byteCode" => Crypto.BlsFpToBytes.RISCV64.StandardCall.imageRegion
local notation "byteInput" => Crypto.BlsFpToBytes.RISCV64.StandardCall.inputRegion
local notation "byteOutput" => Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion
local notation "byteStack" => Crypto.BlsFpToBytes.RISCV64.StandardCall.stackRegion
local notation "bytePool" => Crypto.BlsFpToBytes.RISCV64.StandardCall.constantsRegion

structure BytesEntry {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = Callee.toBytes.base base
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 224#64
  link : s.reg 1#5 = Callee.toBytes.resume base
  input : byteInput s = affineX c.cpu
  output : byteOutput s = output c.cpu
  canonical : (readLimbs s.mem (affineX c.cpu).base).value < Crypto.BlsFpNeg.modulus

def bytesEntry (s : CPU) : CPU := entered .toBytes s

theorem bytes_entered {base : Addr} {c : Invocation base} {s : CPU} (cur : Cursor base c.cpu s 74)
    (reduced : (readLimbs s.mem (affineX c.cpu).base).value < Crypto.BlsFpNeg.modulus) :
    BytesEntry c (bytesEntry s) := by
  have enter := enter_effect .toBytes base s cur.pc
  refine ⟨enter.pc, enter.stack.trans cur.stack, enter.link, ?_, ?_, ?_⟩
  · change (⟨(bytesEntry s).reg 10#5, 48⟩ : Region) = _
    rw [bytesEntry, enter.first]
    change (⟨s.reg 2#5, 48⟩ : Region) = _
    rw [cur.stack, affine_x_eq]
  · change (⟨(bytesEntry s).reg 11#5, 48⟩ : Region) = _
    rw [bytesEntry, enter.second]
    change (⟨s.reg 18#5, 48⟩ : Region) = _
    rw [cur.output]
    rfl
  · rw [bytesEntry, enter.memory]
    exact reduced

theorem BytesEntry.frame {base : Addr} {c : Invocation base} {s : CPU} (enter : BytesEntry c s) :
    byteStack s = leafStack c.cpu := by
  rw [Crypto.BlsFpToBytes.RISCV64.StandardCall.stackRegion, enter.stack, leafStack, RISCV64.frame,
    Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
  rfl

private theorem bytes_input_frame {base : Addr} {c : Invocation base} {s : CPU} (enter : BytesEntry c s)
    (p : Addr) (h : (byteInput s).Contains p) : (RISCV64.frame c.cpu).Contains p := by
  rw [enter.input] at h
  exact regionSlice_inside _ 1376 48 (frame_valid c) (by change 1376 + 48 ≤ 1600; decide) p h

private theorem bytes_exclusive {base : Addr} {c : Invocation base} {s : CPU} (enter : BytesEntry c s)
    (p : Addr) (h : (byteScope (Callee.toBytes.base base) s).exclusive p) : (scope base c.cpu).exclusive p :=
  h.elim (fun v => .inl (enter.output ▸ v))
    (fun v => .inr (leaf_stack_inside c p (enter.frame ▸ v)))

theorem bytes_protected {base : Addr} {c : Invocation base} {s : CPU} (enter : BytesEntry c s)
    (p : Addr) (h : (byteScope (Callee.toBytes.base base) s).protected p) : (scope base c.cpu).protected p := by
  rcases h with (⟨i, code⟩ | literal | ⟨src, _⟩) | write
  · exact .inl (.inl ⟨.toBytes i, code⟩)
  · exact .inl (.inr (.inl (.inr (.inl literal))))
  · exact .inr (.inr (bytes_input_frame enter p src))
  · exact .inr (bytes_exclusive enter p write)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3200000 in
noncomputable def toBytesInvocation {base : Addr} {c : Invocation base} {s : CPU}
    (enter : BytesEntry c s) (ctx : Context c s) : Bytes (Callee.toBytes.base base) := by
  let address := Callee.toBytes.base base
  let grants := byteScope address s
  let cpu := view grants s
  have memory := constants_stable c ctx
  have pool : bytePool address = modulusArea base := toBytes_pool base
  have separated : (byteOutput s).Disjoint (byteInput s) := by
    intro p hit
    exact c.stackOutput p ⟨bytes_input_frame enter p hit.2, enter.output ▸ hit.1⟩
  have codeHeld (i : byteImage) (off : Nat) (fit : off < byteLength i.bytes + 2) :
      grants.protected (i.address address + BitVec.ofNat 64 off) :=
    .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode (.toBytes i)) off fit⟩)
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
    imageValid := fun i => c.validCode (.toBytes i)
    executable := ?_
    imageAlign := fun i => c.codeAligned (.toBytes i)
    stackAlign := by change (s.reg 2#5).toNat % 16 = 0; omega
    returnAlign := by change (s.reg 1#5).toNat % 2 = 0; rw [enter.link]; exact leaf_return_aligned c .toBytes
    inputAlign := ?_
    constantsAlign := pool.symm ▸ memory.modulus.aligned
    stackRoom := by change 400 ≤ (s.reg 2#5).toNat; omega
    stackValid := ?_
    inputValid := ?_
    outputValid := enter.output.symm ▸ c.outputWindow.extent
    constantsValid := pool.symm ▸ memory.modulus.extent
    stackInput := ?_
    stackOutput := ?_
    outputInput := separated
    scopeSeparated := ?_
    readInput := ?_
    readConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    inputCanonical := ?_
    constants := ?_
    inverse := ?_ }
  · intro i off fit
    change UInt8.ofBitVec ((Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem).read8
      (i.address address + BitVec.ofNat 64 off)) = _
    rw [restricted_read8]
    exact ctx.loaded (.toBytes i) off fit
  · intro i
    rw [view_mem, restricted_exec (codeHeld i)]
    exact ctx.executable (.toBytes i)
  · change (byteInput s).base.toNat % 8 = 0
    rw [enter.input, affine_x_eq, ← enter.stack]
    change (s.reg 2#5).toNat % 8 = 0
    omega
  · change (byteStack s).Valid
    rw [enter.frame]
    exact regionSlice_valid _ 976 400 (frame_valid c) (by change 976 + 400 ≤ 1600; decide)
  · change (byteInput s).Valid
    rw [enter.input]
    exact regionSlice_valid _ 1376 48 (frame_valid c) (by change 1376 + 48 ≤ 1600; decide)
  · change (byteStack s).Disjoint (byteInput s)
    rw [enter.frame, enter.input]
    exact regionSlices_disjoint _ 976 400 1376 48 (frame_valid c) (by decide)
      (by change 1376 + 48 ≤ 1600; decide)
  · intro p hit
    exact c.stackOutput p ⟨leaf_stack_inside c p (enter.frame ▸ hit.1), enter.output ▸ hit.2⟩
  · intro p readonly write
    rcases readonly with ⟨i, code⟩ | lit | ⟨input, notOut⟩
    · exact c.noCodeWrite p (bytes_exclusive enter p write) ⟨.toBytes i, code⟩
    · exact c.noConstantWrite p (bytes_exclusive enter p write) (.inr (.inl lit))
    · rcases write with out | stk
      · exact notOut out
      · change (byteStack s).Contains p at stk
        change (byteInput s).Contains p at input
        rw [enter.frame] at stk
        rw [enter.input] at input
        exact regionSlices_disjoint _ 976 400 1376 48 (frame_valid c) (by decide)
          (by change 1376 + 48 ≤ 1600; decide) p ⟨stk, input⟩
  · intro p h
    exact readOne p (.inl (.inr (.inr ⟨h, fun w => separated p ⟨w, h⟩⟩)))
      (ctx.canRead p (c.readFrame p (bytes_input_frame enter p h)))
  · intro p h
    exact readOne p (.inl (.inr (.inl h))) (ctx.canRead p (c.readConstants p (.inr (.inl h))))
  · intro p h
    exact readOne p (.inr (.inr h)) (ctx.canRead p (c.readFrame p (leaf_stack_inside c p (enter.frame ▸ h))))
  · intro p h
    exact writeOne p (.inr h) (ctx.canWrite p (c.writeFrame p (leaf_stack_inside c p (enter.frame ▸ h))))
  · intro p h
    exact writeOne p (.inl h) (ctx.canWrite p (c.writeOutput p (enter.output ▸ h)))
  · change (readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (byteInput s).base).value < _
    rw [read_limbs_view, enter.input]
    exact enter.canonical
  · change readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem grants s.mem) (bytePool address).base = _
    rw [read_limbs_view, pool]
    exact memory.modulusValue
  · rw [view_mem, restricted_read64, pool]
    exact memory.inverseValue

theorem toBytesInvocation_cpu {base : Addr} {c : Invocation base} {s : CPU}
    (enter : BytesEntry c s) (ctx : Context c s) :
    (toBytesInvocation enter ctx).cpu = view (byteScope (Callee.toBytes.base base) s) s := rfl

end Crypto.BlsG1Compress.RISCV64
