import Proofs.BlsFp12Inverse.X86ChildSupport
import Proofs.BlsFp12Mul.X86Multiply

namespace Crypto.BlsFp12Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event byteView_read64)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul.X86_64 (restrict restricted transferred_code local_read local_write restriction_subset)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.BlsFp12Mul.X86_64 (fp6_multiply_weaken)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)

theorem mul_pool_modulus {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s) :
    BlsFpMul.X86_64.readLimbs s.mem (mulPool c.cpu).base = BlsFpNeg.modulusWords := by
  rw [limbs_view]
  exact short_pool_matches c ctx

theorem mul_pool_inverse {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s) :
    s.mem.readSize .q ((mulPool c.cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  rw [← c.mulInverse, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  exact ctx.constants _ (.inr (caller_region_contains_offset _ c.mulPoolValid _ (by change 48 + j.val < 56; omega)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 7000000 in
def multiply_invocation {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s)
    {off : Nat}
    (d : Destination) (a b : Operand) (go : Entered c.cpu s ⟨d, .multiply a b⟩ off)
    (member : (⟨d, .multiply a b⟩, off) ∈ stages)
    (ca : (readFp6 (byteView s.mem) ((layout c.cpu).address a.group a.index)).canonical)
    (cb : (readFp6 (byteView s.mem) ((layout c.cpu).address b.group b.index)).canonical) :
    BlsFp6Mul.X86_64.Invocation (anchor c.cpu x86MulDelta).rip := by
  let sc := BlsFp6Mul.X86_64.parameters s
  let auth := restrict c.authority sc
  have pc : s.rip = (anchor c.cpu x86MulDelta).rip := go.pc
  have addr := multiply_address pc
  have regions (j : BlsFp6Mul.X86_64.Image) : BlsFp6Mul.X86_64.text s j = (Image.multiply j).region c.cpu :=
    congrArg (fun p => Region.mk p (byteLength j.bytes)) (addr j)
  have dst : (BlsFp6Mul.X86_64.layout s).result = (layout c.cpu).address d.group d.index := go.arg0 (.target d) rfl
  have lhs : (BlsFp6Mul.X86_64.layout s).left = (layout c.cpu).address a.group a.index := go.arg1 (.source a) rfl
  have rhs : (BlsFp6Mul.X86_64.layout s).right = (layout c.cpu).address b.group b.index := go.arg2 (.source b) rfl
  have back : BlsFp6Mul.X86_64.link s = regionSlice (frame c.cpu) 1704 8 := link_slice go
  have table : BlsFp6Mul.X86_64.pool s  = mulPool c.cpu := by
    simp only [mulPool, BlsFp6Mul.X86_64.pool, BlsFp6Mul.X86_64.anchor, pc]
  have stackInside (p : Val) (h : (BlsFp6Mul.X86_64.stack s).Contains p) :=
    child_inside c p (child_stack_inside c go 1144 (by decide) p h)
  have linkInside (p : Val) (h : (BlsFp6Mul.X86_64.link s).Contains p) :=
    child_inside c p (link_inside (c := c) go p h)
  have outputInside (p : Val) (h : (fullRegion (BlsFp6Mul.X86_64.layout s).result).Contains p) :=
    output_exclusive c d p (by change (fullRegion ((layout c.cpu).address d.group d.index)).Contains p; exact dst ▸ h)
  have holdsInput {p : Val} (h : (fullRegion (BlsFp6Mul.X86_64.layout s).left).Contains p ∨
      (fullRegion (BlsFp6Mul.X86_64.layout s).right).Contains p) : sc.protected p := by
    by_cases written : (fullRegion (BlsFp6Mul.X86_64.layout s).result).Contains p
    · exact .inr (.inl written)
    · exact .inl (.inr (.inr (.inr ⟨h, written⟩)))
  have childPlaced : BlsFp6Mul.X86_64.Placed s s auth := by
    refine ⟨?_, ?_⟩
    · intro j; rw [addr]; exact ctx.mapped (.multiply j)
    · intro j; rw [addr]
      apply transferred_code (c.codeRights (.multiply j))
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
    outputValid := dst.symm ▸ field_valid (valid_layout c) d.group d.index
    leftValid := lhs.symm ▸ field_valid (valid_layout c) a.group a.index
    rightValid := rhs.symm ▸ field_valid (valid_layout c) b.group b.index
    stackValid := child_stack_valid c go 1144 (by decide)
    linkValid := back.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by decide : 1704+8 ≤ 2344)
    poolValid := table.symm ▸ c.mulPoolValid
    stackCode := fun j p h => c.separated p (.inr (stackInside p h.1)) (.inl ⟨.multiply j, regions j ▸ h.2⟩)
    stackLeft := fun p h => field_child (valid_layout c) a.group a.index p ⟨child_stack_inside c go 1144 (by decide) p h.1,
      (show (fullRegion ((layout c.cpu).address a.group a.index)).Contains p from lhs ▸ h.2)⟩
    stackRight := fun p h => field_child (valid_layout c) b.group b.index p ⟨child_stack_inside c go 1144 (by decide) p h.1,
      (show (fullRegion ((layout c.cpu).address b.group b.index)).Contains p from rhs ▸ h.2)⟩
    stackOutput := fun p h => field_child (valid_layout c) d.group d.index p ⟨child_stack_inside c go 1144 (by decide) p h.1, (show (fullRegion ((layout c.cpu).address d.group d.index)).Contains p from dst ▸ h.2)⟩
    stackLink := ?_
    stackPool := fun p h => c.separated p (.inr (stackInside p h.1)) (.inr (.inl (.inr (table ▸ h.2))))
    outputCode := fun j p h => c.separated p (outputInside p h.1) (.inl ⟨.multiply j, regions j ▸ h.2⟩)
    outputLink := ?_
    outputPool := fun p h => c.separated p (outputInside p h.1) (.inr (.inl (.inr (table ▸ h.2))))
    leftAlias := by rw [dst, lhs]; exact operand_alias _ (valid_layout c) d a
    rightAlias := by rw [dst, rhs]; exact operand_alias _ (valid_layout c) d b
    readLeft := local_read (lhs.symm ▸ read_operand c a) (fun _ h => holdsInput (.inl h))
    readRight := local_read (rhs.symm ▸ read_operand c b) (fun _ h => holdsInput (.inr h))
    readStack := local_read (fun p h => c.readStack p (stackInside p h)) (fun _ h => .inr (.inr h))
    writeStack := local_write (fun p h => c.writeStack p (stackInside p h)) (fun _ h => .inr h)
    readLink := local_read (fun p h => c.readStack p (linkInside p h)) (fun _ h => .inl (.inr (.inr (.inl h))))
    readPool := local_read ((fun p h => c.readConstants p (.inr (table ▸ h)))) (fun _ h => .inl (.inr (.inl h)))
    writeOutput := local_write (dst.symm ▸ write_destination c d) (fun _ h => .inl h)
    leftCanonical := ?_
    rightCanonical := ?_
    stackAligned := nested_stack_aligned c go
    returnCanonical := child_return_canonical c go member
    leftAligned := lhs.symm ▸ field_aligned c a.group a.index
    rightAligned := rhs.symm ▸ field_aligned c b.group b.index
    outputAligned := dst.symm ▸ field_aligned c d.group d.index
    modulus := by rw [table]; exact short_pool_matches c ctx
    inverse := by rw [table]; exact mul_pool_inverse c ctx
  }
  · exact child_stack_link c go 1144 (by decide)
  · intro p h
    exact field_child (valid_layout c) d.group d.index p ⟨link_inside (c := c) go p h.2,
      (show (fullRegion ((layout c.cpu).address d.group d.index)).Contains p from dst ▸ h.1)⟩
  · rw [lhs]
    exact (decode_canonical _).mpr ca
  · rw [rhs]
    exact (decode_canonical _).mpr cb

set_option maxRecDepth 24000 in
set_option maxHeartbeats 7000000 in
theorem multiply_execution {base : Val} (c : Invocation base) {s : Cpu} {off : Nat}
    (ctx : Context c.cpu s) (d : Destination) (a b : Operand)
    (go : Entered c.cpu s ⟨d, .multiply a b⟩ off) (member : (⟨d, .multiply a b⟩, off) ∈ stages)
    (ca : (coefficients (layout c.cpu) (byteView s.mem) a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) (byteView s.mem) b.group b.index).canonical) :
    ∃ out events, ChildResult c s out ⟨d, .multiply a b⟩ events ∧
      BlsFp6Mul.X86_64.Transcript s out (restrict c.authority (BlsFp6Mul.X86_64.parameters s)) events := by
  let inner := multiply_invocation c ctx d a b go member ca cb
  obtain ⟨out, events, path, result, observed⟩ := BlsFp6Mul.X86_64.serial inner
  have linked := fp6_multiply_weaken (restriction_subset c.authority (BlsFp6Mul.X86_64.parameters s)) path
  have actual : Path c.cpu c.authority s events out := by
    simpa only [List.append_nil] using Path.multiply go.pc linked (.nil _)
  refine ⟨out, events, ⟨actual, ⟨?_, ?_⟩, result.returns, result.sp, result.live, result.saved⟩, observed⟩
  · have val := result.value
    have dst : (BlsFp6Mul.X86_64.layout inner.cpu).result = (layout c.cpu).address d.group d.index := go.arg0 (.target d) rfl
    have lhs : (BlsFp6Mul.X86_64.layout inner.cpu).left = (layout c.cpu).address a.group a.index := go.arg1 (.source a) rfl
    have rhs : (BlsFp6Mul.X86_64.layout inner.cpu).right = (layout c.cpu).address b.group b.index := go.arg2 (.source b) rfl
    rw [dst, lhs, rhs] at val
    exact val
  · intro p away dest
    have same := result.frame p (fun hit => away (child_stack_inside c go 1144 (by decide) p hit)) (fun hit => by
      apply dest
      change (fullRegion ((layout c.cpu).address d.group d.index)).Contains p
      exact (show (BlsFp6Mul.X86_64.layout inner.cpu).result = (layout c.cpu).address d.group d.index from
        go.arg0 (.target d) rfl) ▸ hit)
    exact congrArg (fun v => some (none, v)) same

end Crypto.BlsFp12Inverse.X86_64
