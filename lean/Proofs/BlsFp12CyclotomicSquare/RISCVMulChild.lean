import Proofs.BlsFp12CyclotomicSquare.RISCVOperands
import Proofs.BlsFp2Mul.RISCVEqual
import Proofs.BlsFp12CyclotomicSquare.ARMFlow

namespace Crypto.BlsFp12CyclotomicSquare.RISCV64

open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step decode2)
open Crypto.BlsFp12MulLine (multiply2_value add2_value subtract2_value twist2_value decoded_fp2)

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem view view_mem view_register restricted_scope
  restricted_exec restricted_read8 restricted_read64 restore_replay)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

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

def read2 (l : Layout) (m : Memory) (a : Operand) : EthLib.Cryptography.Bls.Fp2 :=
  decode2 (readFp2 m (a.address l))

private theorem mul_text {start s : CPU} (rip : s.pc = (anchor start .multiply).pc)
    (j : BlsFp2Mul.RISCV64.Image) :
    BlsFp2Mul.RISCV64.extent s j = text start (.multiply j) := by
  cases j <;> simp only [BlsFp2Mul.RISCV64.extent, text, Image.addr, Image.bytes, BlsFp2Mul.RISCV64.Image.addr, rip]

private theorem mul_stack {start curr : CPU} (sp : curr.reg 2#5 = (layout start).work) :
    BlsFp2Mul.RISCV64.stack curr = (layout start).child := by
  change (⟨curr.reg 2#5 - 384#64, 384⟩ : Region) = ⟨start.reg 2#5 - 1264#64, 384⟩
  rw [sp]
  congr 1
  change start.reg 2#5 - 880#64 - 384#64 = _
  bv_omega

theorem default_view_read_words (scope : BorrowScope) (m : Memory) (p : Addr) :
    BlsFpNeg.ARM64.readWords (restrictMem scope m) p = BlsFpNeg.ARM64.readWords m p := by
  simp only [BlsFpNeg.ARM64.readWords, restricted_read64]

theorem view_read_coefficients (scope : BorrowScope) (m : Memory) (p : Addr) :
    readFp2 (restrictMem scope m) p = readFp2 m p := by
  simp only [readFp2, default_view_read_words]

private theorem readable_image {scope : BorrowScope} {bytes : List (Array UInt8)} {base : Addr}
    {s : CPU} (loaded : Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes base s.mem) :
    Crypto.P256.ModAdd.RISCV64.Linked.Loaded bytes base (view scope s).mem := by
  intro i h
  change UInt8.ofBitVec ((restrictMem scope s.mem).read8 (base + BitVec.ofNat 64 i)) = _
  rw [restricted_read8]
  exact loaded i h

noncomputable def nested_multiply_inputs {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (d : Destination) (a b : Operand)
    (go : Located c.cpu s ⟨d, .multiply a b⟩)
    (aCan : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (bCan : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    BlsFp2Mul.RISCV64.Invocation (anchor c.cpu .multiply).pc := by
  let sc := BlsFp2Mul.RISCV64.parameters s
  let cpu := view sc s
  have pc : s.pc = (anchor c.cpu .multiply).pc := go.pc
  have ri : ∀ j, BlsFp2Mul.RISCV64.extent cpu j = text c.cpu (.multiply j) := mul_text pc
  have sameScope : BlsFp2Mul.RISCV64.parameters cpu = sc := rfl
  have ru : BlsFp2Mul.RISCV64.destination cpu = fp2Region (d.address (layout c.cpu)) := by
    change fp2Region (s.reg 10#5) = _
    have dst : s.reg 10#5 = d.address (layout c.cpu) := go.output
    rw [dst]
  have ra : BlsFp2Mul.RISCV64.left cpu = fp2Region (a.address (layout c.cpu)) := by
    change fp2Region (s.reg 11#5) = _
    have src : s.reg 11#5 = a.address (layout c.cpu) := go.first
    rw [src]
  have rb : BlsFp2Mul.RISCV64.right cpu = fp2Region (b.address (layout c.cpu)) := by
    change fp2Region (s.reg 12#5) = _
    have src : s.reg 12#5 = b.address (layout c.cpu) := go.second b rfl
    rw [src]
  have rs : BlsFp2Mul.RISCV64.stack cpu = (layout c.cpu).child := mul_stack go.stack
  have rt : BlsFp2Mul.RISCV64.constants cpu = constants c.cpu := by
    change (⟨s.pc + 34520#64, 56⟩ : Region) = _
    rw [pc]
    rfl
  have sValid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid (stack c.cpu) 0 384 c.stackValid (by change 384 ≤ 1264; decide) (by decide)
  have lValid := a.valid (valid_layout c)
  have rValid := b.valid (valid_layout c)
  have dValid := d.valid (valid_layout c)
  have aHeld {p : Addr}
      (h : (BlsFp2Mul.RISCV64.left cpu).Contains p ∨ (BlsFp2Mul.RISCV64.right cpu).Contains p) :
      sc.protected p := by
    rw [← sameScope]
    by_cases w : (BlsFp2Mul.RISCV64.destination cpu).Contains p
    · exact .inr (.inl w)
    · exact .inl (.inr (.inr ⟨h, w⟩))
  have addr (j : BlsFp2Mul.RISCV64.Image) : j.addr cpu = (Image.multiply j).addr c.cpu :=
    congrArg Region.base (ri j)
  have childPlaced : BlsFp2Mul.RISCV64.Placed cpu cpu := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [addr]
      exact readable_image (placed.image (.multiply j))
    · intro j
      rw [addr]
      exact (restricted_exec (scope := sc) (fun i hi => by
        rw [← sameScope]
        exact .inl (.inl ⟨j, ri j ▸ caller_region_contains_offset _ (c.codeValid (.multiply j)) _ hi⟩))).trans
          (placed.exec (.multiply j))
    · intro j; rw [addr]; exact placed.even (.multiply j)
  have localRStack : ReadWindow (layout c.cpu).child s.mem := by
    have old : ReadWindow (layout c.cpu).child c.cpu.mem := by
      rw [child_slice]
      exact shifted_read c.readStack 0 384 (by decide) (by change 384 ≤ 1264; decide)
    exact fun o h e => ctx.grants _ (old o h e)
  have localWStack : WriteWindow (layout c.cpu).child s.mem := by
    have old : WriteWindow (layout c.cpu).child c.cpu.mem := by
      rw [child_slice]
      exact shifted_write c.writeStack 0 384 (by decide) (by change 384 ≤ 1264; decide)
    exact fun o h e => ctx.grants _ (old o h e)
  refine {
    cpu := cpu
    pc := pc
    placed := childPlaced
    grants := ?_
    authority := sameScope.symm ▸ restricted_scope sc s.mem
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.multiply j)
    constantValid := rt.symm ▸ c.poolValid
    leftValid := ra.symm ▸ lValid
    rightValid := rb.symm ▸ rValid
    resultValid := ru.symm ▸ dValid
    stackValid := rs.symm ▸ sValid
    stackSepCode := ?_
    stackSepPool := ?_
    stackSepLeft := by rw [rs, ra]; exact child_operand c a
    stackSepRight := by rw [rs, rb]; exact child_operand c b
    stackSepResult := by rw [rs, ru]; exact child_destination c d
    resultSepCode := ?_
    resultSepPool := ?_
    leftAlias := by rw [ru, ra]; exact operand_alias c d a
    rightAlias := by rw [ru, rb]; exact operand_alias c d b
    leftCanonical := ?_
    rightCanonical := ?_
    alignedStack := ?_
    alignedReturn := go.link
    alignedResult := by rw [ru]; exact destination_aligned c d
    alignedLeft := by rw [ra]; exact operand_aligned c a
    alignedRight := by rw [rb]; exact operand_aligned c b
    modulusValue := ?_
    negInverseValue := ?_
  }
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact restrict_reads (ra.symm ▸ lValid) (ra.symm ▸ operand_read c ctx a) (fun _ h => aHeld (.inl h))
    · exact restrict_reads (rb.symm ▸ rValid) (rb.symm ▸ operand_read c ctx b) (fun _ h => aHeld (.inr h))
    · apply restrict_reads (rt.symm ▸ c.poolValid)
      · rw [rt]
        exact fun o h e => ctx.grants _ (c.grantsPool o h e)
      · intro p h; rw [← sameScope]; exact .inl (.inr (.inl h))
    · apply restrict_writes (ru.symm ▸ dValid) (ru.symm ▸ operand_write c ctx d)
      intro p h; rw [← sameScope]; exact .inl h
    · apply restrict_reads (rs.symm ▸ sValid) (rs.symm ▸ localRStack)
      intro p h; rw [← sameScope]; exact .inr (.inr h)
    · apply restrict_writes (rs.symm ▸ sValid) (rs.symm ▸ localWStack)
      intro p h; rw [← sameScope]; exact .inr h
  · intro j; rw [rs, ri]
    exact fun p h => c.stackCode (.multiply j) p ⟨child_inside c p h.1, h.2⟩
  · rw [rs, rt]
    exact fun p h => c.stackPool p ⟨child_inside c p h.1, h.2⟩
  · intro j; rw [ru, ri]
    intro p h
    exact (output_held c d p h.1).elim
      (fun stk => c.stackCode (.multiply j) p ⟨stk, h.2⟩)
      (fun buffer => c.resultCode (.multiply j) p ⟨buffer, h.2⟩)
  · rw [ru, rt]
    intro p h
    exact (output_held c d p h.1).elim
      (fun stk => c.stackPool p ⟨stk, h.2⟩)
      (fun buffer => c.resultPool p ⟨buffer, h.2⟩)
  · rw [ra]
    change (readFp2 (restrictMem sc s.mem) (a.address (layout c.cpu))).canonical
    rw [view_read_coefficients]
    exact aCan
  · rw [rb]
    change (readFp2 (restrictMem sc s.mem) (b.address (layout c.cpu))).canonical
    rw [view_read_coefficients]
    exact bCan
  · change (s.reg 2#5).toNat % 16 = 0
    rw [go.stack]
    change (c.cpu.reg 2 - 880#64).toNat % 16 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod,
      show (c.cpu.reg 2).toNat % 16 = 0 from c.alignedStack]
    decide
  · rw [rt]
    change BlsFpNeg.ARM64.readWords (restrictMem sc s.mem) (constants c.cpu).base = _
    rw [default_view_read_words]
    exact ctx.modulus
  · rw [rt, view_mem, restricted_read64]
    exact ctx.inverse

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem multiply_execution {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s)
    (ctx : Context c.cpu s) (d : Destination) (a b : Operand) (go : Located c.cpu s ⟨d, .multiply a b⟩)
    (aCan : (readFp2 s.mem (a.address (layout c.cpu))).canonical) (bCan : (readFp2 s.mem (b.address (layout c.cpu))).canonical) :
    ∃ out events, Path c.cpu s events out ∧ Step (layout c.cpu) ⟨d, .multiply a b⟩ s.mem out.mem ∧
      out.pc = s.reg 1#5 ∧ out.reg 2#5 = (layout c.cpu).work ∧
      (∀ k : Fin 13, out.reg (frameSlot k.val).register = s.reg (frameSlot k.val).register) ∧
      (out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5) ∧
      ∃ (p : Addr) (inv : BlsFp2Mul.RISCV64.Invocation p),
        inv.cpu = view (BlsFp2Mul.RISCV64.parameters s) s ∧ events = BlsFp2Mul.RISCV64.trace inv.cpu := by
  let scope := BlsFp2Mul.RISCV64.parameters s
  let inner := nested_multiply_inputs c placed ctx d a b go aCan bCan
  obtain ⟨native, result⟩ := BlsFp2Mul.RISCV64.full_execution inner
  have serialPath := lift_multiply (show inner.cpu.pc = (anchor c.cpu .multiply).pc from go.pc) native
  obtain ⟨out, path, agrees, unchanged⟩ := restore_path (scope := scope) serialPath s rfl
  let events := BlsFp2Mul.RISCV64.trace inner.cpu
  have regs (r : Reg) :
      (BlsFp2Mul.RISCV64.complete inner.cpu).reg r = out.reg r :=
    (congrArg (fun x : CPU => x.reg r) agrees).trans (view_register _ _ _)
  have returned : out.pc = s.reg 1#5 :=
    (congrArg CPU.pc agrees).symm.trans result.returns
  have outSp : out.reg 2#5 = (layout c.cpu).work := (regs _).symm.trans (result.stack.trans go.stack)
  refine ⟨out, events, path, ⟨?_, ?_⟩, returned, outSp,
    fun k => (regs _).symm.trans (result.saved k),
    ⟨(regs _).symm.trans result.platform.1, (regs _).symm.trans result.platform.2⟩, _, inner, rfl, rfl⟩
  · have numeric := result.value
    change (readFp2 (BlsFp2Mul.RISCV64.complete inner.cpu).mem (s.reg 10#5)).values =
      BlsFp2Mul.reference (readFp2 (restrictMem scope s.mem) (s.reg 11#5)).bytes
        (readFp2 (restrictMem scope s.mem) (s.reg 12#5)).bytes at numeric
    have dst : s.reg 10#5 = d.address (layout c.cpu) := go.output
    have lhs : s.reg 11#5 = a.address (layout c.cpu) := go.first
    have rhs : s.reg 12#5 = b.address (layout c.cpu) := go.second b rfl
    rw [congrArg CPU.mem agrees, view_mem, view_read_coefficients, view_read_coefficients, view_read_coefficients,
      dst, lhs, rhs] at numeric
    refine ⟨read2 (layout c.cpu) s.mem a * read2 (layout c.cpu) s.mem b, ?_, ?_⟩
    · cases a <;> cases b <;> rfl
    · exact numeric.trans (multiply2_value _ _ aCan bCan).symm
  · intro p avoidStack avoidOutput
    apply unchanged p
    intro h
    rcases h with outHit | stackHit
    · apply avoidOutput
      change (fp2Region (s.reg 10#5)).Contains p at outHit
      change (fp2Region (d.address (layout c.cpu))).Contains p
      exact (show s.reg 10#5 = d.address (layout c.cpu) from go.output) ▸ outHit
    · apply avoidStack
      exact mul_stack go.stack ▸ stackHit

structure ChildResult (initial s out : CPU) (site : Site) : Prop where
  value : Step (layout initial) site s.mem out.mem
  returns : out.pc = s.reg 1#5
  stack : out.reg 2#5 = s.reg 2#5
  resultPointer : out.reg 9#5 = s.reg 9#5
  leftPointer : out.reg 18#5 = s.reg 18#5
  rightPointer : out.reg 19#5 = s.reg 19#5
  gp : out.reg 3#5 = s.reg 3#5
  tp : out.reg 4#5 = s.reg 4#5

end Crypto.BlsFp12CyclotomicSquare.RISCV64
