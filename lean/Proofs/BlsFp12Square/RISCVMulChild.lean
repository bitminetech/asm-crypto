import Proofs.BlsFp12Square.RISCVOperands
import Proofs.BlsFp6Mul.RISCVSerial

namespace Crypto.BlsFp12Square.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.BlsFp6Neg (fullRegion readFp6 readFp2)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem view view_mem view_register restricted_scope
  restricted_exec restricted_read8 restricted_read64 restore_replay default_view_read_words view_read_coefficients)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem view_fp6 (sc : BorrowScope) (m : Memory) (p : Addr) :
    readFp6 (restrictMem sc m) p = readFp6 m p := by
  unfold readFp6
  congr 1
  funext i
  exact view_read_coefficients sc m _

theorem restore_path {scope : BorrowScope} {start small output : CPU} {events : List (List Access)}
    (path : Path start small events output) (actual : CPU) (seen : small = view scope actual) :
    ∃ out, Path start actual events out ∧ output = view scope out ∧
      ∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl⟩
  | segment image lead _ ih =>
    obtain ⟨mid, head, eq, changes⟩ := restore_replay lead actual seen
    obtain ⟨out, tail, final, remaining⟩ := ih mid eq
    exact ⟨out, .segment image head tail, final, fun p away => (remaining p away).trans (changes p away)⟩

set_option maxRecDepth 24000 in
private theorem mul_addr {start s : CPU} (pc : s.pc = (anchor start .multiply).pc)
    (j : BlsFp6Mul.RISCV64.Image) : j.addr s = (Image.multiply j).addr start := by
  cases j <;> simp only [Image.addr, BlsFp6Mul.RISCV64.Image.addr, BlsFp6Mul.RISCV64.anchor, pc]
  all_goals
    rename_i sub
    cases sub <;> simp only [BlsFp2Mul.RISCV64.Image.addr, BlsFp2Add.RISCV64.Image.addr,
      BlsFp2Sub.RISCV64.Image.addr, BlsFp2MulNr.RISCV64.Image.addr,
      BlsFp2Add.RISCV64.calleeAddr, BlsFp2Sub.RISCV64.calleeAddr]

private theorem mul_stack {start s : CPU} (sp : s.reg 2#5 = (layout start).scratch) :
    BlsFp6Mul.RISCV64.stack s = (layout start).child := by
  change (⟨s.reg 2#5 - 1264#64, 1264⟩ : Region) = ⟨start.reg 2#5 - 2240#64, 1264⟩
  rw [sp]
  apply congrArg (fun x => Region.mk x 1264)
  change start.reg 2#5 - 976#64 - 1264#64 = _
  bv_omega

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
noncomputable def multiply_invocation {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (i : Fin 3) (a b : Operand)
    (go : Located c.cpu s ⟨.scratch i, .multiply a b⟩)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical) :
    BlsFp6Mul.RISCV64.Invocation (anchor c.cpu .multiply).pc := by
  let sc := BlsFp6Mul.RISCV64.parameters s
  let cpu := view sc s
  have pc : s.pc = (anchor c.cpu .multiply).pc := go.pc
  have addr (j : BlsFp6Mul.RISCV64.Image) : j.addr cpu = (Image.multiply j).addr c.cpu := mul_addr pc j
  have textEq (j : BlsFp6Mul.RISCV64.Image) :
      BlsFp6Mul.RISCV64.text cpu j = text c.cpu (.multiply j) :=
    congrArg (fun p => Region.mk p (byteLength j.bytes + 2)) (addr j)
  have re : (BlsFp6Mul.RISCV64.layout cpu).result = workAt (layout c.cpu) i := go.output
  have le : (BlsFp6Mul.RISCV64.layout cpu).left = a.address (layout c.cpu) := go.first
  have ri : (BlsFp6Mul.RISCV64.layout cpu).right = b.address (layout c.cpu) := go.second b rfl
  have st : BlsFp6Mul.RISCV64.stack cpu = (layout c.cpu).child := mul_stack go.stack
  have const : BlsFp6Mul.RISCV64.constants cpu = constants c.cpu := by
    change BlsFp6Mul.RISCV64.constants s = constants c.cpu
    unfold constants BlsFp6Mul.RISCV64.constants
    rw [pc]
  have validChild : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1264 ≤ 2240; decide) (by decide)
  have av := operand_valid (valid_layout c) a
  have bv := operand_valid (valid_layout c) b
  have dv := work_valid (valid_layout c) i
  have protectedInput {p : Addr}
      (h : (fullRegion (BlsFp6Mul.RISCV64.layout cpu).left).Contains p ∨
        (fullRegion (BlsFp6Mul.RISCV64.layout cpu).right).Contains p) : sc.protected p := by
    by_cases output : (fullRegion (BlsFp6Mul.RISCV64.layout cpu).result).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr ⟨h, output⟩))
  have stackRead : ReadWindow (layout c.cpu).child s.mem := by
    have init : ReadWindow (layout c.cpu).child c.cpu.mem := by
      rw [child_slice]
      exact shifted_read c.readStack 0 1264 (by decide) (by change 1264 ≤ 2240; decide)
    exact fun o a h => ctx.grants _ (init o a h)
  have stackWrite : WriteWindow (layout c.cpu).child s.mem := by
    have init : WriteWindow (layout c.cpu).child c.cpu.mem := by
      rw [child_slice]
      exact shifted_write c.writeStack 0 1264 (by decide) (by change 1264 ≤ 2240; decide)
    exact fun o a h => ctx.grants _ (init o a h)
  refine {
    cpu := cpu
    pc := pc
    placed := ?_
    permissions := restricted_scope sc s.mem
    codeValid := fun j => (textEq j).symm ▸ c.codeValid (.multiply j)
    stackValid := st.symm ▸ validChild
    poolValid := const.symm ▸ c.poolValid
    leftValid := le.symm ▸ av
    rightValid := ri.symm ▸ bv
    resultValid := re.symm ▸ dv
    stackCode := ?_
    stackLeft := by rw [st, le]; exact child_operand c a
    stackRight := by rw [st, ri]; exact child_operand c b
    stackResult := by rw [st, re]; exact child_operand c (.scratch i)
    stackPool := ?_
    resultCode := ?_
    resultPool := ?_
    aliasLeft := by rw [re, le]; exact operand_alias c i a
    aliasRight := by rw [re, ri]; exact operand_alias c i b
    canonicalLeft := ?_
    canonicalRight := ?_
    grantsLeft := restrict_reads (le.symm ▸ av) (le.symm ▸ operand_read c ctx a)
      (fun _ h => protectedInput (.inl h))
    grantsRight := restrict_reads (ri.symm ▸ bv) (ri.symm ▸ operand_read c ctx b)
      (fun _ h => protectedInput (.inr h))
    grantsResult := restrict_writes (re.symm ▸ dv) (re.symm ▸ operand_write c ctx i) (fun _ h => .inl h)
    grantsPool := ?_
    readStack := restrict_reads (st.symm ▸ validChild) (st.symm ▸ stackRead) (fun _ h => .inr (.inr h))
    writeStack := restrict_writes (st.symm ▸ validChild) (st.symm ▸ stackWrite) (fun _ h => .inr h)
    alignedStack := ?_
    alignedReturn := go.link
    alignedLeft := le.symm ▸ operand_aligned c a
    alignedRight := ri.symm ▸ operand_aligned c b
    alignedOutput := re.symm ▸ operand_aligned c (.scratch i)
    modulus := ?_
    inverse := ?_
  }
  · refine ⟨?_, ?_, ?_⟩
    · intro j off fits
      rw [addr]
      change UInt8.ofBitVec ((restrictMem sc s.mem).read8 ((Image.multiply j).addr c.cpu + BitVec.ofNat 64 off)) = _
      rw [restricted_read8]
      exact placed.image (.multiply j) off fits
    · intro j
      rw [addr]
      exact (restricted_exec (scope := sc) (fun off fits => .inl (.inl
        ⟨j, textEq j ▸ caller_region_contains_offset _ (c.codeValid (.multiply j)) _ fits⟩))).trans
        (placed.exec (.multiply j))
    · intro j; rw [addr]; exact placed.even (.multiply j)
  · intro j; rw [st, textEq]
    exact fun p h => c.stackCode (.multiply j) p ⟨child_inside c p h.1, h.2⟩
  · rw [st, const]
    exact fun p h => c.stackPool p ⟨child_inside c p h.1, h.2⟩
  · intro j; rw [re, textEq]
    exact fun p h => c.stackCode (.multiply j) p
      ⟨work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p h.1), h.2⟩
  · rw [re, const]
    exact fun p h => c.stackPool p ⟨work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p h.1), h.2⟩
  · rw [le, view_mem, view_fp6]
    exact (decode_canonical _).mpr ca
  · rw [ri, view_mem, view_fp6]
    exact (decode_canonical _).mpr cb
  · have granted : ReadWindow (constants c.cpu) s.mem := fun o a h => ctx.grants _ (c.grantsPool o a h)
    exact restrict_reads (const.symm ▸ c.poolValid) (const.symm ▸ granted) (fun _ h => .inl (.inr (.inl h)))
  · change (s.reg 2#5).toNat % 16 = 0
    rw [go.stack]
    change (c.cpu.reg 2 - 976#64).toNat % 16 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, show (c.cpu.reg 2).toNat % 16 = 0 from c.alignedStack]
    decide
  · rw [const, view_mem, default_view_read_words]
    exact ctx.modulus
  · rw [const, view_mem, restricted_read64]
    exact ctx.inverse

structure ChildResult (initial s out : CPU) (site : Site) : Prop where
  value : Step (layout initial) site s.mem out.mem
  returns : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  resultPointer : out.reg 9#5 = s.reg 9#5
  leftPointer : out.reg 18#5 = s.reg 18#5
  rightPointer : out.reg 19#5 = s.reg 19#5
  gp : out.reg 3#5 = s.reg 3#5
  tp : out.reg 4#5 = s.reg 4#5

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6500000 in
theorem multiply_execution {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (i : Fin 3) (a b : Operand)
    (go : Located c.cpu s ⟨.scratch i, .multiply a b⟩)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical) :
    ∃ out events, Path c.cpu s events out ∧ ChildResult c.cpu s out ⟨.scratch i, .multiply a b⟩ ∧
      ∃ (p : Addr) (inv : BlsFp6Mul.RISCV64.Invocation p),
        inv.cpu = view (BlsFp6Mul.RISCV64.parameters s) s ∧ BlsFp6Mul.RISCV64.Transcript inv.cpu events := by
  let sc := BlsFp6Mul.RISCV64.parameters s
  let child := multiply_invocation c placed ctx i a b go ca cb
  obtain ⟨final, events, path, native, seen⟩ := BlsFp6Mul.RISCV64.serial child
  obtain ⟨out, actual, same, frame⟩ := restore_path (scope := sc)
    (lift_multiply (child := child.cpu) (fun j => mul_addr (s := child.cpu) go.pc j) path) s rfl
  have reg (r : Reg) : final.reg r = out.reg r :=
    (congrArg (fun t : CPU => t.reg r) same).trans (view_register _ _ _)
  have dst : (BlsFp6Mul.RISCV64.layout child.cpu).result = workAt (layout c.cpu) i := go.output
  have lhs : (BlsFp6Mul.RISCV64.layout child.cpu).left = a.address (layout c.cpu) := go.first
  have rhs : (BlsFp6Mul.RISCV64.layout child.cpu).right = b.address (layout c.cpu) := go.second b rfl
  refine ⟨out, events, actual, ⟨⟨?_, ?_⟩, (congrArg CPU.pc same).symm.trans native.returns,
    (reg _).symm.trans native.sp, (reg _).symm.trans (native.saved 2),
    (reg _).symm.trans (native.saved 3), (reg _).symm.trans (native.saved 4),
    (reg _).symm.trans native.platform.1, (reg _).symm.trans native.platform.2⟩, _, child, rfl, seen⟩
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
      change (fullRegion (workAt (layout c.cpu) i)).Contains p
      exact dst ▸ hit
    · exact away (mul_stack go.stack ▸ hit)

end Crypto.BlsFp12Square.RISCV64
