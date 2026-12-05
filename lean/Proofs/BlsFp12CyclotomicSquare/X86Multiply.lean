import Proofs.BlsFp12CyclotomicSquare.X86Operands
import Proofs.BlsFp12MulLine.Values
import Proofs.BlsFp6Mul.X86Operands
import Proofs.BlsFp2Mul.X86OuterFrame

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open Crypto.BlsFp12CyclotomicSquare.ARM64 (Step decode2)
open Crypto.BlsFp12MulLine (multiply2_value add2_value subtract2_value twist2_value)
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Mul.X86_64 (restrict transferred_code restricted restriction_subset local_read local_write multiply_weaken)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem child_text {c s : Cpu} (rip : s.rip = (anchor c .multiply).rip)
    (i : BlsFp2Mul.X86_64.Image) :
    BlsFp2Mul.X86_64.imageRegion s i = text c (.multiply i) := by
  cases i <;> simp only [BlsFp2Mul.X86_64.imageRegion, text, Image.addr, Image.bytes,
    BlsFp2Mul.X86_64.Image.address, rip]

private theorem child_stack_eq {c s : Cpu} (sp : s.regs.get .rsp = (layout c).work - 8#64) :
    BlsFp2Mul.X86_64.stackRegion s = childStack c := by
  change (⟨s.regs.get .rsp - 312#64, 312⟩ : Region) = ⟨c.regs.get .rsp - 1144#64 + 0#64, 312⟩
  rw [sp, BitVec.add_zero]
  congr 1
  change c.regs.get .rsp - 824#64 - 8#64 - 312#64 = c.regs.get .rsp - 1144#64
  bv_omega

private theorem small_stack_child {base : Val} (c : Invocation base) (p : Val) :
    (childStack c.cpu).Contains p → (layout c.cpu).child.Contains p := by
  intro h
  change (c.cpu.regs.get .rsp - 1144#64 + 0#64).toNat ≤ p.toNat ∧
    p.toNat < (c.cpu.regs.get .rsp - 1144#64 + 0#64).toNat + 312 at h
  change (c.cpu.regs.get .rsp - 1144#64).toNat ≤ p.toNat ∧
    p.toNat < (c.cpu.regs.get .rsp - 1144#64).toNat + 320
  rw [BitVec.add_zero] at h
  exact ⟨h.1, by have := h.2; omega⟩

private theorem small_stack_sep {base : Val} (c : Invocation base) (a : Operand) :
    (childStack c.cpu).Disjoint (fp2Region (a.address (layout c.cpu))) := by
  intro p ⟨inner, op⟩
  exact a.apart_child (valid_layout c) p ⟨small_stack_child c p inner, op⟩

theorem output_held {base : Val} (c : Invocation base) (d : Destination) (p : Val) :
    (fp2Region (d.address (layout c.cpu))).Contains p →
      (stack c.cpu).Contains p ∨ (layout c.cpu).resultRegion.Contains p := by
  intro hit
  have held := d.inside (valid_layout c) p hit
  cases d with
  | output i => exact .inr held
  | scratch i => exact .inl (work_inside c p held)

def nested_multiply_inputs {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (d : Destination) (a b : Operand) (go : Located c.cpu s ⟨d, .multiply a b⟩)
    (aCan : (readFp2 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (bCan : (readFp2 (byteView s.mem) (b.address (layout c.cpu))).canonical) :
    BlsFp2Mul.X86_64.Invocation (anchor c.cpu .multiply).rip := by
  let sc := BlsFp2Mul.X86_64.parameters s
  let authority := restrict c.authority sc
  have ri : ∀ j, BlsFp2Mul.X86_64.imageRegion s j = text c.cpu (.multiply j) := child_text go.pc
  have ru : BlsFp2Mul.X86_64.outputRegion s = fp2Region (d.address (layout c.cpu)) := by
    have dst : s.regs.get .rdi = d.address (layout c.cpu) := go.output
    simp only [BlsFp2Mul.X86_64.outputRegion, fp2Region, dst]
  have ra : BlsFp2Mul.X86_64.leftRegion s = fp2Region (a.address (layout c.cpu)) := by
    have src : s.regs.get .rsi = a.address (layout c.cpu) := go.first
    simp only [BlsFp2Mul.X86_64.leftRegion, fp2Region, src]
  have rb : BlsFp2Mul.X86_64.rightRegion s = fp2Region (b.address (layout c.cpu)) := by
    have src : s.regs.get .rdx = b.address (layout c.cpu) := go.second b rfl
    simp only [BlsFp2Mul.X86_64.rightRegion, fp2Region, src]
  have rs := child_stack_eq go.stack
  have rl : BlsFp2Mul.X86_64.linkRegion s = childLink c.cpu := child_link_eq c go.stack
  have rt : BlsFp2Mul.X86_64.poolRegion s = pool c.cpu := by
    have pc : s.rip = (anchor c.cpu .multiply).rip := go.pc
    simp only [BlsFp2Mul.X86_64.poolRegion, pool, pc]
  have sValid : (childStack c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 312 ≤ 1144; decide) (by decide)
  have lValid : (childLink c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 312+8 ≤ 1144; decide) (by decide)
  have st (p : Val) : (childStack c.cpu).Contains p → (stack c.cpu).Contains p :=
    fun h => child_inside c p (small_stack_child c p h)
  have ln (p : Val) : (childLink c.cpu).Contains p → (stack c.cpu).Contains p :=
    slice_inside _ _ _ c.stackValid (by change 312+8 ≤ 1144; decide) (by decide) p
  have operand {p : Val}
      (h : (BlsFp2Mul.X86_64.leftRegion s).Contains p ∨ (BlsFp2Mul.X86_64.rightRegion s).Contains p) :
      sc.protected p := by
    by_cases a : (BlsFp2Mul.X86_64.outputRegion s).Contains p
    · exact .inr (.inl a)
    · exact .inl (.inr (.inr (.inr ⟨h, a⟩)))
  have img (j : BlsFp2Mul.X86_64.Image) : j.address s = (Image.multiply j).addr c.cpu :=
    congrArg Region.base (ri j)
  have innerPlace : BlsFp2Mul.X86_64.Placed s s authority := by
    constructor
    · intro j; rw [img]; exact placed.image (.multiply j)
    · intro j
      rw [img]
      apply transferred_code (placed.exec (.multiply j))
      intro p fits
      exact .inl (.inl ⟨j, by rw [ri]; exact caller_region_contains_offset _ (c.codeValid (.multiply j)) p fits⟩)
  refine {
    cpu := s
    authority := authority
    pc := go.pc
    live := go.live
    placed := innerPlace
    scopeAuthority := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.multiply j)
    leftValid := ra.symm ▸ a.valid (valid_layout c)
    rightValid := rb.symm ▸ b.valid (valid_layout c)
    outputValid := ru.symm ▸ d.valid (valid_layout c)
    stackValid := rs.symm ▸ sValid
    linkValid := rl.symm ▸ lValid
    poolValid := rt.symm ▸ c.poolValid
    stackCode := ?_
    outputCode := ?_
    stackLeft := by rw [rs, ra]; exact small_stack_sep c a
    stackRight := by rw [rs, rb]; exact small_stack_sep c b
    stackOutput := by
      rw [rs, ru]
      exact fun p ⟨inner, op⟩ => d.apart_child (valid_layout c) p ⟨small_stack_child c p inner, op⟩
    stackLink := by
      rw [rs, rl]
      exact slices_disjoint _ 0 312 312 8 c.stackValid
        (by decide) (by change 312+8 ≤ 1144; decide) (by decide) (by decide)
    stackPool := by rw [rs, rt]; exact fun p h => c.stackPool p ⟨st p h.1, h.2⟩
    outputLink := ?_
    outputPool := ?_
    aliasLeft := ?_
    aliasRight := ?_
    readLeft := local_read (ra.symm ▸ operand_read c a) (fun _ h => operand (.inl h))
    readRight := local_read (rb.symm ▸ operand_read c b) (fun _ h => operand (.inr h))
    readStack := local_read (rs.symm ▸ fun p h => c.readStack p (st p h)) (fun _ h => .inr (.inr h))
    writeStack := local_write (rs.symm ▸ fun p h => c.writeStack p (st p h)) (fun _ h => .inr h)
    readPool := local_read (rt.symm ▸ c.readPool) (fun _ h => .inl (.inr (.inl h)))
    readLink := local_read (rl.symm ▸ fun p h => c.readStack p (ln p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    writeOutput := local_write (ru.symm ▸ operand_write c d) (fun _ h => .inl h)
    leftCanonical := ?_
    rightCanonical := ?_
    leftAligned := by rw [ra]; exact operand_aligned c a
    rightAligned := by rw [rb]; exact operand_aligned c b
    outputAligned := by rw [ru]; exact destination_aligned c d
    stackAligned := nested_stack_aligned c go.stack
    returnCanonical := go.returnCanonical
    localCanonical := ?_
    calleeCanonical := ?_
    modulusValue := by rw [rt]; exact ctx.modulus
    inverseValue := by rw [rt]; exact ctx.inverse
  }
  · intro j; rw [rs, ri]
    exact fun p h => c.stackCode (.multiply j) p ⟨st p h.1, h.2⟩
  · intro j; rw [ru, ri]
    intro p h
    exact (output_held c d p h.1).elim
      (fun stk => c.stackCode (.multiply j) p ⟨stk, h.2⟩)
      (fun buffer => c.resultCode (.multiply j) p ⟨buffer, h.2⟩)
  · rw [ru, rl]
    intro p h
    exact d.apart_child (valid_layout c) p ⟨child_link_inside c p h.2, h.1⟩
  · rw [ru, rt]
    intro p h
    exact (output_held c d p h.1).elim
      (fun stk => c.stackPool p ⟨stk, h.2⟩)
      (fun buffer => c.resultPool p ⟨buffer, h.2⟩)
  · rw [ru, ra]; exact operand_alias c d a
  · rw [ru, rb]; exact operand_alias c d b
  · rw [ra]; exact aCan
  · rw [rb]; exact bCan
  · intro site
    change X86.canonical (BlsFp2Mul.X86_64.Image.wrapper.address s +
      BitVec.ofNat 64 (site.x86Offset + 5)) = true
    exact ((innerPlace.code .wrapper).code _ (by cases site <;> decide +kernel)).1
  · intro site
    rw [BlsFp2Mul.X86_64.callee_image]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((innerPlace.code (BlsFp2Mul.X86_64.operationImage site.operation)).code 0
        (by cases site <;> decide +kernel)).1

theorem multiply_execution {base : Val} (c : Invocation base) {s : Cpu} (placed : Placed c.cpu s c.authority)
    (ctx : Context c.cpu s) (d : Destination) (a b : Operand) (go : Located c.cpu s ⟨d, .multiply a b⟩)
    (aCan : (readFp2 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (bCan : (readFp2 (byteView s.mem) (b.address (layout c.cpu))).canonical) :
    let out := BlsFp2Mul.X86_64.complete s
    ∃ events, Path c.cpu c.authority s events out ∧
      Step (layout c.cpu) ⟨d, .multiply a b⟩ (byteView s.mem) (byteView out.mem) ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = (layout c.cpu).work ∧
      out.ms = none ∧ (∀ k : Fin 6, out.regs.get (savedReg k) = s.regs.get (savedReg k)) ∧
      ∃ (k : Val) (invoke : BlsFp2Mul.X86_64.Invocation k), invoke.cpu = s ∧
        invoke.authority = restrict c.authority (BlsFp2Mul.X86_64.parameters s) ∧
        BlsFp2Mul.X86_64.CallObservation invoke.cpu invoke.authority events := by
  let inner := nested_multiply_inputs c placed ctx d a b go aCan bCan
  have core := BlsFp2Mul.X86_64.full_execution inner
  obtain ⟨events, native, result, seen⟩ := core
  have head := multiply_weaken (restriction_subset c.authority (BlsFp2Mul.X86_64.parameters s)) native
  have actual : Path c.cpu c.authority s events (BlsFp2Mul.X86_64.complete s) := by
    simpa only [List.append_nil] using Path.multiply go.pc head (.nil _)
  refine ⟨events, actual, ⟨?_, ?_⟩, result.returns, ?_, result.live, result.saved, _, inner, rfl, rfl, seen⟩
  · have numeric := result.value
    have dst : s.regs.get .rdi = d.address (layout c.cpu) := go.output
    have lhs : s.regs.get .rsi = a.address (layout c.cpu) := go.first
    have rhs : s.regs.get .rdx = b.address (layout c.cpu) := go.second b rfl
    change (readFp2 (byteView (BlsFp2Mul.X86_64.complete s).mem) (s.regs.get .rdi)).values =
      BlsFp2Mul.reference (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes
        (readFp2 (byteView s.mem) (s.regs.get .rdx)).bytes at numeric
    rw [dst, lhs, rhs] at numeric
    refine ⟨read2 (layout c.cpu) (byteView s.mem) a * read2 (layout c.cpu) (byteView s.mem) b, ?_, ?_⟩
    · cases a <;> cases b <;> rfl
    · exact numeric.trans (multiply2_value _ _ aCan bCan).symm
  · intro p childAway resultAway
    apply native.outer_frame (restricted c.authority (BlsFp2Mul.X86_64.parameters s)) p
    intro hit
    rcases hit with field | frame
    · apply resultAway
      change (fp2Region (s.regs.get .rdi)).Contains p at field
      have atDst : s.regs.get .rdi = d.address (layout c.cpu) := go.output
      change (fp2Region (d.address (layout c.cpu))).Contains p
      exact atDst ▸ field
    · apply childAway
      exact small_stack_child c p (child_stack_eq go.stack ▸ frame)
  · have finalStack : (BlsFp2Mul.X86_64.complete s).regs.get .rsp = s.regs.get .rsp + 8#64 :=
      result.stack
    rw [finalStack, go.stack, BitVec.sub_add_cancel]

end Crypto.BlsFp12CyclotomicSquare.X86_64
