import Proofs.BlsFp12Inverse.X86ChildSupport
import Proofs.BlsFp6Sub.X86Run
import Proofs.BlsFp6Sub.X86Return
import Proofs.BlsFp12Mul.RISCVBinary
import Proofs.BlsFp12Inverse.Values

namespace Crypto.BlsFp12Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (fullRegion readFp6 readFp2 coefficientRegion)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.BlsFp12Mul.RISCV64 (lane_bound)
open Crypto.BlsFp12Mul (value_sub)

private theorem subtract_pool {outer s : Cpu} (pc : s.rip = (anchor outer x86SubDelta).rip) :
    BlsFp6Sub.X86_64.constants s = shortPool outer := by
  change (⟨s.rip + BitVec.ofInt 64 BlsFp6Sub.x86ReferenceDelta +
    BitVec.ofInt 64 BlsFp2Sub.x86ReferenceDelta + BitVec.ofNat 64 BlsFpSub.x86ModulusOffset, 48⟩ : Region) =
    ⟨outer.rip + BitVec.ofInt 64 x86MulDelta + BitVec.ofInt 64 BlsFp6Mul.x86MulDelta + 58848#64, 48⟩
  rw [pc]
  simp only [anchor, BitVec.add_assoc]
  rfl

namespace Sub

open Crypto.BlsFp6Sub.X86_64 (Boundary destination left right outerLink)

set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

private theorem code_sizes :
    0 < Crypto.Keccak256.byteLength (BlsFp6Sub.X86_64.Image.quadratic.bytes) ∧
    0 < Crypto.Keccak256.byteLength (BlsFp6Sub.X86_64.Image.coefficient.bytes) ∧
    BlsFp2Add.X86_64.callOffset false + 5 < Crypto.Keccak256.byteLength (BlsFp6Sub.X86_64.Image.quadratic.bytes) ∧
    BlsFp2Add.X86_64.callOffset true + 5 < Crypto.Keccak256.byteLength (BlsFp6Sub.X86_64.Image.quadratic.bytes) := by
  decide +kernel

private theorem resume_sizes (lane : Fin 3) :
    BlsFp6Sub.X86_64.callOffset lane + 5 < Crypto.Keccak256.byteLength (BlsFp6Sub.X86_64.Image.wrapper.bytes) := by
  fin_cases lane <;> decide +kernel

private theorem call_addresses {s : Cpu} {auth : Authority} (mapped : BlsFp6Sub.X86_64.Placed s s auth) :
    canonical (BlsFp6Sub.X86_64.calleeAddr s.rip) = true ∧
    canonical (BlsFp2Sub.X86_64.calleeAddr (BlsFp6Sub.X86_64.calleeAddr s.rip)) = true ∧
    canonical (BlsFp2Sub.X86_64.resume (BlsFp6Sub.X86_64.calleeAddr s.rip) false) = true ∧
    canonical (BlsFp2Sub.X86_64.resume (BlsFp6Sub.X86_64.calleeAddr s.rip) true) = true ∧
    (∀ lane, canonical (BlsFp6Sub.X86_64.resume s.rip lane) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have yes := ((mapped.code .quadratic).code 0 code_sizes.1).1
    simpa only [BlsFp6Sub.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using yes
  · have yes := ((mapped.code .coefficient).code 0 code_sizes.2.1).1
    simpa only [BlsFp6Sub.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using yes
  · exact ((mapped.code .quadratic).code (BlsFp2Add.X86_64.callOffset false + 5) code_sizes.2.2.1).1
  · exact ((mapped.code .quadratic).code (BlsFp2Add.X86_64.callOffset true + 5) code_sizes.2.2.2).1
  · intro lane
    exact ((mapped.code .wrapper).code (BlsFp6Sub.X86_64.callOffset lane + 5)
      (resume_sizes lane)).1

private theorem child_placement {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (pc : s.rip = (anchor c.cpu x86SubDelta).rip) :
    BlsFp6Sub.X86_64.Placed s s c.authority := by
  constructor
  · intro i
    rw [subtract_address pc]
    exact ctx.mapped (.subtract i)
  · intro i
    rw [subtract_address pc]
    exact c.codeRights (.subtract i)

theorem child_boundary {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (ctx : Context c.cpu s)
    {off : Nat} (here : Entered c.cpu s ⟨d, .subtract a b⟩ off)
    (ca : (readFp6 (byteView s.mem) ((layout c.cpu).address a.group a.index)).canonical)
    (cb : (readFp6 (byteView s.mem) ((layout c.cpu).address b.group b.index)).canonical)
    (member : (⟨d, .subtract a b⟩, off) ∈ stages) :
    BlsFp6Sub.X86_64.Boundary s := by
  have pc : s.rip = (anchor c.cpu x86SubDelta).rip := here.pc
  have mapped := child_placement c ctx pc
  have table := subtract_pool pc
  have leftEq : left s = (layout c.cpu).field a.group a.index := congrArg fullRegion (here.arg1 (.source a) rfl)
  have rightEq : right s = (layout c.cpu).field b.group b.index := congrArg fullRegion (here.arg2 (.source b) rfl)
  have dst : destination s = (layout c.cpu).field d.group d.index := congrArg fullRegion (here.arg0 (.target d) rfl)
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    child_stack_inside c here 128 (by decide) p h
  have addressCheck := call_addresses mapped
  refine {
    live := here.live
    target := addressCheck.1
    fpTarget := addressCheck.2.1
    fpReturnLow := addressCheck.2.2.1
    fpReturnHigh := addressCheck.2.2.2.1
    resumeCanonical := addressCheck.2.2.2.2
    returnCanonical := child_return_canonical c here member
    dstValid := dst.symm ▸ field_valid (valid_layout c) d.group d.index
    leftValid := leftEq.symm ▸ field_valid (valid_layout c) a.group a.index
    rightValid := rightEq.symm ▸ field_valid (valid_layout c) b.group b.index
    stackValid := child_stack_valid c here 128 (by decide)
    constantsValid := table.symm ▸ short_pool_valid c
    outerLinkValid := by
      change (⟨s.regs.get .rsp, 8⟩ : Region).Valid
      rw [link_slice here]
      exact regionSlice_valid _ _ _ (frame_valid c) (by decide : 1704+8 ≤ 2344)
    separateLeft := fun p h => field_child (valid_layout c) a.group a.index p ⟨inChild p h.1, leftEq ▸ h.2⟩
    separateRight := fun p h => field_child (valid_layout c) b.group b.index p ⟨inChild p h.1, rightEq ▸ h.2⟩
    separateOutput := fun p h => field_child (valid_layout c) d.group d.index p ⟨inChild p h.1, dst ▸ h.2⟩
    separateTable := fun p h => short_pool_separate c p (.inr (child_inside c p (inChild p h.1))) (table ▸ h.2)
    separateReturn := ?_
    outputTable := ?_
    outputReturn := fun p h => field_child (valid_layout c) d.group d.index p ⟨link_inside (c := c) here p h.2, dst ▸ h.1⟩
    aliasLeft := ?_
    aliasRight := ?_
    leftCanonical := ?_
    rightCanonical := ?_
    modulus := ?_
  }
  · exact child_stack_link c here 128 (by decide)
  · intro p h
    exact short_pool_separate c p (output_exclusive c d p (dst ▸ h.1)) (table ▸ h.2)
  · rw [dst, leftEq]; exact operand_alias _ (valid_layout c) d a
  · rw [dst, rightEq]; exact operand_alias _ (valid_layout c) d b
  · intro i; rw [leftEq]; exact lane_bound ca i
  · intro i; rw [rightEq]; exact lane_bound cb i
  · rw [table]
    exact short_pool_matches c ctx

theorem checked_grants {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    {off : Nat} (ctx : Context c.cpu s) (here : Entered c.cpu s ⟨d, .subtract a b⟩ off) :
    BlsFp6Sub.X86_64.Placed s s c.authority ∧ BlsFp6Sub.X86_64.Grants s c.authority := by
  have pc : s.rip = (anchor c.cpu x86SubDelta).rip := here.pc
  have mapped := child_placement c ctx pc
  have table := subtract_pool pc
  have leftEq : left s = (layout c.cpu).field a.group a.index := congrArg fullRegion (here.arg1 (.source a) rfl)
  have rightEq : right s = (layout c.cpu).field b.group b.index := congrArg fullRegion (here.arg2 (.source b) rfl)
  have dst : destination s = (layout c.cpu).field d.group d.index := congrArg fullRegion (here.arg0 (.target d) rfl)
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    child_stack_inside c here 128 (by decide) p h
  exact ⟨mapped, {
    left := leftEq.symm ▸ read_operand c a
    right := rightEq.symm ▸ read_operand c b
    pool := fun p h => c.readConstants p (.inr (short_pool_inside c.cpu p (table ▸ h)))
    stackRead := fun p h => c.readStack p (child_inside c p (inChild p h))
    stackWrite := fun p h => c.writeStack p (child_inside c p (inChild p h))
    resultWrite := dst.symm ▸ write_destination c d

    outer := fun p h => c.readStack p (child_inside c p (link_inside (c := c) here p h))
  }⟩

attribute [local irreducible] BlsFp6Sub.X86_64.fullRun

theorem execute {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (ctx : Context c.cpu s)
    {off : Nat} (here : Entered c.cpu s ⟨d, .subtract a b⟩ off)
    (ca : (readFp6 (byteView s.mem) ((layout c.cpu).address a.group a.index)).canonical)
    (cb : (readFp6 (byteView s.mem) ((layout c.cpu).address b.group b.index)).canonical)
    (member : (⟨d, .subtract a b⟩, off) ∈ stages) :
    ∃ trace : BlsFp6Sub.X86_64.Trace, Path c.cpu c.authority s trace.events (BlsFp6Sub.X86_64.fullRun s) ∧
      ChildResult c s (BlsFp6Sub.X86_64.fullRun s) ⟨d, .subtract a b⟩ trace.events ∧
      BlsFp6Sub.X86_64.Routes s c.authority trace ∧ Boundary s := by
  have bnd := child_boundary c d a b ctx here ca cb member
  obtain ⟨mapped, grants⟩ := checked_grants c d a b ctx here
  have pc : s.rip = (anchor c.cpu x86SubDelta).rip := here.pc
  have leftEq : left s = (layout c.cpu).field a.group a.index := congrArg fullRegion (here.arg1 (.source a) rfl)
  have rightEq : right s = (layout c.cpu).field b.group b.index := congrArg fullRegion (here.arg2 (.source b) rfl)
  have dst : destination s = (layout c.cpu).field d.group d.index := congrArg fullRegion (here.arg0 (.target d) rfl)
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    child_stack_inside c here 128 (by decide) p h
  obtain ⟨trace, routes, run⟩ := BlsFp6Sub.X86_64.run s bnd mapped grants
  have linked : Path c.cpu c.authority s trace.events (BlsFp6Sub.X86_64.fullRun s) := by
    simpa only [List.append_nil] using Path.subtract pc run (.nil _)
  have native := BlsFp6Sub.X86_64.serial s bnd
  refine ⟨trace, linked, ⟨linked, ⟨?_, ?_⟩, native.pc, native.sp, native.live, native.restored⟩, routes, bnd⟩
  · have val := BlsFp6Sub.X86_64.serial_reference s bnd
    change (readFp6 (byteView (BlsFp6Sub.X86_64.fullRun s).mem) ((layout c.cpu).address d.group d.index)).values =
      fromFp6 (Operation.evaluate (read (layout c.cpu) (byteView s.mem)) (.subtract a b))
    simp only [Operation.evaluate, read]
    rw [value_sub _ _ ca cb]
    unfold BlsFp6Sub.X86_64.leftInput BlsFp6Sub.X86_64.rightInput at val
    rw [dst, leftEq, rightEq] at val
    exact val
  · intro p noChild noOutput
    exact congrArg (fun v => some (none, v)) (native.frame p (fun h => noOutput (dst ▸ h))
      (fun h => noChild (inChild p h)))

end Sub

end Crypto.BlsFp12Inverse.X86_64
