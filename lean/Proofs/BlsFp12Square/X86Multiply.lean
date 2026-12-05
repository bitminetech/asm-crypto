import Proofs.BlsFp12Square.X86Operands
import Proofs.BlsFp6Mul.X86Serial

namespace Crypto.BlsFp12Square.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.BlsFp12Mul.X86_64 (fp6_multiply_weaken)
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul.X86_64
  (restrict restricted restriction_subset transferred_code local_read local_write)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 18000 in
private theorem mul_addr {start s : Cpu} (pc : s.rip = (anchor start .multiply).rip)
    (j : BlsFp6Mul.X86_64.Image) : j.addr s = (Image.multiply j).addr start := by
  cases j <;> simp only [BlsFp6Mul.X86_64.Image.addr, BlsFp6Mul.X86_64.anchor, Image.addr, pc]
  all_goals
    rename_i nested
    cases nested <;> rfl

private theorem child_stack_eq {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (layout c.cpu).scratch - 8#64) :
    BlsFp6Mul.X86_64.stack s = childStack c.cpu := by
  change (⟨s.regs.get .rsp - 1144#64, 1144⟩ : Region) = ⟨c.cpu.regs.get .rsp - 2072#64 + 0#64, 1144⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p 1144)
  change c.cpu.regs.get .rsp - 920#64 - 8#64 - 1144#64 = _
  bv_omega

private theorem mul_stack_in_child {base : Val} (c : Invocation base) (p : Val) :
    (childStack c.cpu).Contains p → (layout c.cpu).child.Contains p := by
  intro h
  change (c.cpu.regs.get .rsp - 2072#64 + 0#64).toNat ≤ p.toNat ∧
    p.toNat < (c.cpu.regs.get .rsp - 2072#64 + 0#64).toNat + 1144 at h
  rw [BitVec.add_zero] at h
  exact ⟨h.1, by have := h.2; change p.toNat < (c.cpu.regs.get .rsp - 2072#64).toNat + 1152; omega⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
def multiply_invocation {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (i : Fin 3) (a b : Operand) (go : Located c.cpu s ⟨.scratch i, .multiply a b⟩)
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical) :
    BlsFp6Mul.X86_64.Invocation (anchor c.cpu .multiply).rip := by
  let sc := BlsFp6Mul.X86_64.parameters s
  let auth := restrict c.authority sc
  have pc : s.rip = (anchor c.cpu .multiply).rip := go.pc
  have addr := mul_addr pc
  have regions (j : BlsFp6Mul.X86_64.Image) : BlsFp6Mul.X86_64.text s j = text c.cpu (.multiply j) :=
    congrArg (fun p => Region.mk p (byteLength j.bytes)) (addr j)
  have dst : (BlsFp6Mul.X86_64.layout s).result = workAt (layout c.cpu) i := go.output
  have lhs : (BlsFp6Mul.X86_64.layout s).left = a.address (layout c.cpu) := go.first
  have rhs : (BlsFp6Mul.X86_64.layout s).right = b.address (layout c.cpu) := go.second b rfl
  have stk := child_stack_eq c go.stack
  have back : BlsFp6Mul.X86_64.link s = childLink c.cpu := child_link_eq c go.stack
  have table : BlsFp6Mul.X86_64.pool s = pool c.cpu := by
    simp only [pool, BlsFp6Mul.X86_64.pool, BlsFp6Mul.X86_64.anchor, pc]
  have stackInside (p : Val) (h : (BlsFp6Mul.X86_64.stack s).Contains p) :=
    child_inside c p (mul_stack_in_child c p (stk ▸ h))
  have linkInside (p : Val) (h : (BlsFp6Mul.X86_64.link s).Contains p) :=
    child_inside c p (child_link_inside c p (back ▸ h))
  have outputInside (p : Val) (h : (fullRegion (BlsFp6Mul.X86_64.layout s).result).Contains p) :=
    work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p (dst ▸ h))
  have holdsInput {p : Val} (h : (fullRegion (BlsFp6Mul.X86_64.layout s).left).Contains p ∨
      (fullRegion (BlsFp6Mul.X86_64.layout s).right).Contains p) : sc.protected p := by
    by_cases written : (fullRegion (BlsFp6Mul.X86_64.layout s).result).Contains p
    · exact .inr (.inl written)
    · exact .inl (.inr (.inr (.inr ⟨h, written⟩)))
  have childPlaced : BlsFp6Mul.X86_64.Placed s s auth := by
    refine ⟨?_, ?_⟩
    · intro j; rw [addr]; exact placed.image (.multiply j)
    · intro j; rw [addr]
      apply transferred_code (placed.exec (.multiply j))
      exact fun p fits => .inl (.inl ⟨j, regions j ▸ caller_region_contains_offset _ (c.codeValid (.multiply j)) _ fits⟩)
  refine {
    cpu := s
    authority := auth
    pc := pc
    live := go.live
    placed := childPlaced
    permissions := restricted c.authority sc
    wx := fun p ex wr => c.wx p ex.1 wr.1
    codeValid := fun j => (regions j).symm ▸ c.codeValid (.multiply j)
    outputValid := dst.symm ▸ work_valid (valid_layout c) i
    leftValid := lhs.symm ▸ operand_valid (valid_layout c) a
    rightValid := rhs.symm ▸ operand_valid (valid_layout c) b
    stackValid := stk.symm ▸ slice_valid _ _ _ c.stackValid (by change 1144 ≤ 2072; decide) (by decide)
    linkValid := back.symm ▸ slice_valid _ _ _ c.stackValid (by change 1144+8 ≤ 2072; decide) (by decide)
    poolValid := table.symm ▸ c.poolValid
    stackCode := fun j p h => c.stackCode (.multiply j) p ⟨stackInside p h.1, regions j ▸ h.2⟩
    stackLeft := fun p h => child_operand c a p ⟨mul_stack_in_child c p (stk ▸ h.1), lhs ▸ h.2⟩
    stackRight := fun p h => child_operand c b p ⟨mul_stack_in_child c p (stk ▸ h.1), rhs ▸ h.2⟩
    stackOutput := fun p h => child_operand c (.scratch i) p ⟨mul_stack_in_child c p (stk ▸ h.1), (show (fullRegion (workAt (layout c.cpu) i)).Contains p from dst ▸ h.2)⟩
    stackLink := ?_
    stackPool := fun p h => c.stackPool p ⟨stackInside p h.1, table ▸ h.2⟩
    outputCode := fun j p h => c.stackCode (.multiply j) p ⟨outputInside p h.1, regions j ▸ h.2⟩
    outputLink := ?_
    outputPool := fun p h => c.stackPool p ⟨outputInside p h.1, table ▸ h.2⟩
    leftAlias := by rw [dst, lhs]; exact operand_alias c i a
    rightAlias := by rw [dst, rhs]; exact operand_alias c i b
    readLeft := local_read (lhs.symm ▸ operand_read c a) (fun _ h => holdsInput (.inl h))
    readRight := local_read (rhs.symm ▸ operand_read c b) (fun _ h => holdsInput (.inr h))
    readStack := local_read (fun p h => c.readStack p (stackInside p h)) (fun _ h => .inr (.inr h))
    writeStack := local_write (fun p h => c.writeStack p (stackInside p h)) (fun _ h => .inr h)
    readLink := local_read (fun p h => c.readStack p (linkInside p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    readPool := local_read (table.symm ▸ c.readPool) (fun _ h => .inl (.inr (.inl h)))
    writeOutput := local_write (dst.symm ▸ operand_write c i) (fun _ h => .inl h)
    leftCanonical := ?_
    rightCanonical := ?_
    stackAligned := nested_stack_aligned c go.stack
    returnCanonical := go.returnCanonical
    leftAligned := lhs.symm ▸ operand_aligned c a
    rightAligned := rhs.symm ▸ operand_aligned c b
    outputAligned := dst.symm ▸ operand_aligned c (.scratch i)
    modulus := by rw [table]; exact ctx.modulus
    inverse := by rw [table]; exact ctx.inverse
  }
  · rw [stk, back]
    exact slices_disjoint _ 0 1144 1144 8 c.stackValid (by decide)
      (by change 1144+8 ≤ 2072; decide) (by decide) (by decide)
  · intro p h
    exact (valid_layout c).childWork p ⟨child_link_inside c p (back ▸ h.2),
      Crypto.BlsFp12Square.work_inside (valid_layout c) i p (dst ▸ h.1)⟩
  · rw [lhs]
    exact (decode_canonical _).mpr ca
  · rw [rhs]
    exact (decode_canonical _).mpr cb

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
theorem multiply_execution {base : Val} (c : Invocation base) {s : Cpu}
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (i : Fin 3) (a b : Operand) (go : Located c.cpu s ⟨.scratch i, .multiply a b⟩)
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical) :
    ∃ out events, Path c.cpu c.authority s events out ∧ ChildResult c.cpu s out ⟨.scratch i, .multiply a b⟩ ∧
      ∃ (p : Val) (inv : BlsFp6Mul.X86_64.Invocation p),
        inv.cpu = s ∧ inv.authority = restrict c.authority (BlsFp6Mul.X86_64.parameters s) ∧
          BlsFp6Mul.X86_64.Transcript inv.cpu out inv.authority events := by
  let inner := multiply_invocation c placed ctx i a b go ca cb
  obtain ⟨out, events, path, result, observed⟩ := BlsFp6Mul.X86_64.serial inner
  have linked := fp6_multiply_weaken (restriction_subset c.authority (BlsFp6Mul.X86_64.parameters s)) path
  have actual : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.multiply (mul_addr go.pc) linked (.nil _)
  refine ⟨out, events, actual, ⟨⟨?_, ?_⟩, result.returns, result.sp, result.live, result.saved⟩, _, inner, rfl, rfl, observed⟩
  · have val := result.value
    have dst : (BlsFp6Mul.X86_64.layout inner.cpu).result = workAt (layout c.cpu) i := go.output
    have lhs : (BlsFp6Mul.X86_64.layout inner.cpu).left = a.address (layout c.cpu) := go.first
    have rhs : (BlsFp6Mul.X86_64.layout inner.cpu).right = b.address (layout c.cpu) := go.second b rfl
    rw [dst, lhs, rhs] at val
    exact val
  · intro p away dest
    have same := result.frame p
      (fun hit => away (mul_stack_in_child c p (child_stack_eq c go.stack ▸ hit))) (fun hit => by
        apply dest
        change (fullRegion (workAt (layout c.cpu) i)).Contains p
        exact (show (BlsFp6Mul.X86_64.layout inner.cpu).result = workAt (layout c.cpu) i from go.output) ▸ hit)
    exact congrArg (fun v => some (none, v)) same

end Crypto.BlsFp12Square.X86_64
