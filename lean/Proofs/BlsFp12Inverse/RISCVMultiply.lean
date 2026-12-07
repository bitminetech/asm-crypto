import Proofs.BlsFp12Inverse.RISCVChildSupport
import Proofs.BlsFp12Mul.RISCVMulChild

namespace Crypto.BlsFp12Inverse.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_read64 restricted_exec
  restricted_scope restrict_reads restrict_writes view_register view_mem default_view_read_words)
open Crypto.BlsFp12Mul.RISCV64 (view_fp6)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp6Neg.RISCV64 (ReadWindow WriteWindow)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem even_return {origin s : CPU} {site off} (here : Entered origin s site off)
    (pc : origin.pc.toNat % 2 = 0) (even : off % 2 = 0) : (s.reg 1#5).toNat % 2 = 0 := by
  rw [here.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, pc, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
noncomputable def multiply_invocation {base : Addr} (c : Invocation base) {s : CPU}
    (ctx : Context c s) (d : Destination) (a b : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨d, .multiply a b⟩ off) (even : off % 2 = 0)
    (ca : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical)
    (cb : (readFp6 s.mem ((layout c.cpu).address b.group b.index)).canonical) :
    BlsFp6Mul.RISCV64.Invocation (anchor c.cpu riscvMulDelta).pc := by
  let sc := BlsFp6Mul.RISCV64.parameters s
  let cpu := view sc s
  have pc : s.pc = (anchor c.cpu riscvMulDelta).pc := go.pc
  have addr (j : BlsFp6Mul.RISCV64.Image) : j.addr cpu = (Image.multiply j).address c.cpu := multiply_image pc j
  have textEq (j : BlsFp6Mul.RISCV64.Image) :
      BlsFp6Mul.RISCV64.text cpu j = (Image.multiply j).region c.cpu :=
    congrArg (fun p => Region.mk p (byteLength j.bytes + 2)) (addr j)
  have re : (BlsFp6Mul.RISCV64.layout cpu).result = (layout c.cpu).address d.group d.index := go.argument0 (.target d) rfl
  have le : (BlsFp6Mul.RISCV64.layout cpu).left = (layout c.cpu).address a.group a.index := go.argument1 (.source a) rfl
  have ri : (BlsFp6Mul.RISCV64.layout cpu).right = (layout c.cpu).address b.group b.index := go.argument2 (.source b) rfl
  have st : BlsFp6Mul.RISCV64.stack cpu = nestedStack s 1264 := rfl
  have const : BlsFp6Mul.RISCV64.constants cpu = mulPool c.cpu := by
    change BlsFp6Mul.RISCV64.constants s = _
    unfold mulPool BlsFp6Mul.RISCV64.constants
    rw [pc]
  have validChild := nested_stack_valid c go 1264 (by decide)
  have av := field_valid (valid_layout c) a.group a.index
  have bv := field_valid (valid_layout c) b.group b.index
  have dv := field_valid (valid_layout c) d.group d.index
  have within (p : Addr) (hit : (nestedStack s 1264).Contains p) : (layout c.cpu).child.Contains p :=
    nested_stack_inside c go 1264 (by decide) p hit
  have protectedInput {p : Addr}
      (h : (fullRegion (BlsFp6Mul.RISCV64.layout cpu).left).Contains p ∨
        (fullRegion (BlsFp6Mul.RISCV64.layout cpu).right).Contains p) : sc.protected p := by
    by_cases output : (fullRegion (BlsFp6Mul.RISCV64.layout cpu).result).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr ⟨h, output⟩))
  have stackRead : ReadWindow (nestedStack s 1264) s.mem :=
    range_read validChild (nested_stack_alignment c go 1264 (by decide))
      (fun p hit => ctx.canRead p (c.readStack p (child_inside c p (within p hit))))
  have stackWrite : WriteWindow (nestedStack s 1264) s.mem :=
    range_write validChild (nested_stack_alignment c go 1264 (by decide))
      (fun p hit => ctx.canWrite p (c.writeStack p (child_inside c p (within p hit))))
  refine {
    cpu := cpu
    pc := pc
    placed := ?_
    permissions := restricted_scope sc s.mem
    codeValid := fun j => (textEq j).symm ▸ (c.placement (.multiply j)).window.noWrap
    stackValid := st.symm ▸ validChild
    poolValid := const.symm ▸ c.mulPoolWindow.extent
    leftValid := le.symm ▸ av
    rightValid := ri.symm ▸ bv
    resultValid := re.symm ▸ dv
    stackCode := ?_
    stackLeft := by rw [st, le]; exact fun p h => field_child (valid_layout c) a.group a.index p ⟨within p h.1, h.2⟩
    stackRight := by rw [st, ri]; exact fun p h => field_child (valid_layout c) b.group b.index p ⟨within p h.1, h.2⟩
    stackResult := by rw [st, re]; exact fun p h => field_child (valid_layout c) d.group d.index p ⟨within p h.1, h.2⟩
    stackPool := ?_
    resultCode := ?_
    resultPool := ?_
    aliasLeft := by rw [re, le]; exact destination_alias _ (valid_layout c) d a
    aliasRight := by rw [re, ri]; exact destination_alias _ (valid_layout c) d b
    canonicalLeft := ?_
    canonicalRight := ?_
    grantsLeft := restrict_reads (le.symm ▸ av) (le.symm ▸ operand_read_at c ctx a)
      (fun _ h => protectedInput (.inl h))
    grantsRight := restrict_reads (ri.symm ▸ bv) (ri.symm ▸ operand_read_at c ctx b)
      (fun _ h => protectedInput (.inr h))
    grantsResult := restrict_writes (re.symm ▸ dv) (re.symm ▸ destination_write_at c ctx d) (fun _ h => .inl h)
    grantsPool := ?_
    readStack := restrict_reads (st.symm ▸ validChild) (st.symm ▸ stackRead) (fun _ h => .inr (.inr h))
    writeStack := restrict_writes (st.symm ▸ validChild) (st.symm ▸ stackWrite) (fun _ h => .inr h)
    alignedStack := ?_
    alignedReturn := by
      change (s.reg 1#5).toNat % 2 = 0
      exact even_return go (ctx.mapped.aligned .wrapper) even
    alignedLeft := le.symm ▸ address_aligned c a.group a.index
    alignedRight := ri.symm ▸ address_aligned c b.group b.index
    alignedOutput := re.symm ▸ address_aligned c d.group d.index
    modulus := ?_
    inverse := ?_
  }
  · refine ⟨?_, ?_, ?_⟩
    · intro j off fits
      rw [addr]
      change UInt8.ofBitVec ((restrictMem sc s.mem).read8 ((Image.multiply j).address c.cpu + BitVec.ofNat 64 off)) = _
      rw [restricted_read8]
      exact ctx.mapped.code (.multiply j) off fits
    · intro j
      rw [addr]
      exact (restricted_exec (scope := sc) (fun off fits => .inl (.inl
        ⟨j, textEq j ▸ caller_region_contains_offset ((Image.multiply j).region c.cpu) ((c.placement (.multiply j)).window.noWrap) _ fits⟩))).trans
        (ctx.mapped.exec (.multiply j))
    · intro j; rw [addr]; exact ctx.mapped.aligned (.multiply j)
  · intro j; rw [st, textEq]
    exact fun p h => c.separated p (.inr (child_inside c p (within p h.1))) (.inl ⟨.multiply j, h.2⟩)
  · rw [st, const]
    exact fun p h => c.separated p (.inr (child_inside c p (within p h.1))) (.inr (.inl (.inr h.2)))
  · intro j; rw [re, textEq]
    exact fun p h => c.separated p (output_exclusive c d p h.1) (.inl ⟨.multiply j, h.2⟩)
  · rw [re, const]
    exact fun p h => c.separated p (output_exclusive c d p h.1) (.inr (.inl (.inr h.2)))
  · rw [le, view_mem, view_fp6]
    exact (decode_canonical _).mpr ca
  · rw [ri, view_mem, view_fp6]
    exact (decode_canonical _).mpr cb
  · have granted : ReadWindow (mulPool c.cpu) s.mem :=
      range_read c.mulPoolWindow.extent c.mulPoolWindow.aligned
        (fun p h => ctx.canRead p (c.readConstants p (.inr h)))
    exact restrict_reads (const.symm ▸ c.mulPoolWindow.extent) (const.symm ▸ granted) (fun _ h => .inl (.inr (.inl h)))
  · change (s.reg 2#5).toNat % 16 = 0
    rw [go.pointers.work]
    change (c.cpu.reg 2 - 688#64).toNat % 16 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, show (c.cpu.reg 2).toNat % 16 = 0 from c.stackAligned]
    decide
  · rw [const, view_mem, default_view_read_words]
    exact short_pool_matches c ctx
  · rw [const, view_mem, restricted_read64]
    have agrees : ReadSame s.mem c.cpu.mem (mulPool c.cpu) := fun p h => ctx.constant p (.inr h)
    exact (agrees.word c.mulPoolWindow.extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.mulInverse

set_option maxRecDepth 24000 in
set_option maxHeartbeats 7000000 in
theorem multiply_execution {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (ctx : Context c s) (d : Destination) (a b : Operand)
    (go : Entered c.cpu s ⟨d, .multiply a b⟩ off) (even : off % 2 = 0)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    ∃ out events, ChildResult c s out ⟨d, .multiply a b⟩ events ∧
      BlsFp6Mul.RISCV64.Transcript (view (BlsFp6Mul.RISCV64.parameters s) s) events := by
  let sc := BlsFp6Mul.RISCV64.parameters s
  let child := multiply_invocation c ctx d a b go even ca cb
  obtain ⟨final, events, path, native, seen⟩ := BlsFp6Mul.RISCV64.serial child
  obtain ⟨out, actual, same, frame⟩ := BlsFp6Mul.RISCV64.restore_path (scope := sc) path s rfl
  obtain ⟨linked, finalCtx⟩ := embed_multiply (child := child.cpu) ctx go.pc actual
  have reg (r : Reg) : final.reg r = out.reg r :=
    (congrArg (fun t : CPU => t.reg r) same).trans (view_register _ _ _)
  have dst : (BlsFp6Mul.RISCV64.layout child.cpu).result = (layout c.cpu).address d.group d.index := go.argument0 (.target d) rfl
  have lhs : (BlsFp6Mul.RISCV64.layout child.cpu).left = (layout c.cpu).address a.group a.index := go.argument1 (.source a) rfl
  have rhs : (BlsFp6Mul.RISCV64.layout child.cpu).right = (layout c.cpu).address b.group b.index := go.argument2 (.source b) rfl
  have kept : Kept s out := restored_frame (fun i => (reg _).symm.trans (native.saved i)) (by
    intro r h
    rcases h with rfl | rfl
    · exact (reg _).symm.trans native.platform.1
    · exact (reg _).symm.trans native.platform.2)
  refine ⟨out, events, ⟨linked, finalCtx, ⟨?_, ?_⟩, (congrArg CPU.pc same).symm.trans native.returns,
    (reg _).symm.trans native.sp, kept⟩, seen⟩
  · have h := native.value
    rw [dst, lhs, rhs, congrArg CPU.mem same, view_mem, view_fp6] at h
    change _ = BlsFp6Mul.ethlibReference (readFp6 (restrictMem sc s.mem) _).bytes
      (readFp6 (restrictMem sc s.mem) _).bytes at h
    rw [view_fp6, view_fp6] at h
    exact h
  · intro p away outside
    apply frame p
    intro touch
    rcases touch with hit | hit
    · apply outside
      change (fullRegion ((layout c.cpu).address d.group d.index)).Contains p
      exact dst ▸ hit
    · exact away (nested_stack_inside c go 1264 (by decide) p hit)

end Crypto.BlsFp12Inverse.RISCV64
