import Proofs.BlsFp12Square.X86Pool
import Proofs.BlsFp6Add.X86Run
import Proofs.BlsFp6Add.X86Return
import Proofs.BlsFp6Sub.X86Run
import Proofs.BlsFp6Sub.X86Return

namespace Crypto.BlsFp12Square.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside coefficient_valid value_add value_sub)
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (fullRegion readFp6 readFp2 coefficientRegion)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

theorem short_link_valid {base : Val} (c : Invocation base) : (childLink c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 1144+8 ≤ 2072; decide) (by decide)

theorem short_stack_eq {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (layout c.cpu).scratch - 8#64) (n start : Nat)
    (fit : BitVec.ofNat 64 start + BitVec.ofNat 64 n = 1144#64) :
    (⟨s.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = slice (stack c.cpu) start n := by
  change (⟨s.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) =
    ⟨c.cpu.regs.get .rsp - 2072#64 + BitVec.ofNat 64 start, n⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p n)
  change c.cpu.regs.get .rsp - 920#64 - 8#64 - BitVec.ofNat 64 n = _
  bv_omega

theorem short_stack_inside {base : Val} (c : Invocation base) (p : Val) {start n : Nat}
    (fit : start + n ≤ 1152) (small : 0 < n) :
    (slice (stack c.cpu) start n).Contains p → (layout c.cpu).child.Contains p := by
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1152 ≤ 2072; decide) (by decide)
  have eq : slice (stack c.cpu) start n = slice (layout c.cpu).child start n := rfl
  rw [eq]
  exact slice_inside _ _ _ valid fit small p

theorem short_pool_valid {base : Val} (c : Invocation base) : (shortPool c.cpu).Valid :=
  slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)

theorem short_pool_inside {base : Val} (c : Invocation base) (p : Val) :
    (shortPool c.cpu).Contains p → (pool c.cpu).Contains p :=
  slice_inside _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide) p

theorem out_valid {base : Val} (c : Invocation base) (o : Destination) :
    (fullRegion (o.address (layout c.cpu))).Valid := by
  cases o with
  | scratch i => exact work_valid (valid_layout c) i
  | result i => exact coefficient_valid c.outputValid i

theorem out_inside {base : Val} (c : Invocation base) (o : Destination) (p : Val)
    (hit : (fullRegion (o.address (layout c.cpu))).Contains p) :
    (stack c.cpu).Contains p ∨ (whole (layout c.cpu).result).Contains p := by
  cases o with
  | scratch i => exact .inl (work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p hit))
  | result i => exact .inr (coefficient_inside c.outputValid i p hit)

theorem out_write {base : Val} (c : Invocation base) (o : Destination) :
    Write (fullRegion (o.address (layout c.cpu))) c.authority := by
  intro p h
  exact (out_inside c o p h).elim (c.writeStack p) (c.writeOutput p)

-- The scalar addition's CMOV reads words already written by that addition.
theorem out_read {base : Val} (c : Invocation base) (o : Destination) :
    Read (fullRegion (o.address (layout c.cpu))) c.authority := by
  cases o with
  | result i => exact fun p hit => c.readOutput p (coefficient_inside c.outputValid i p hit)
  | scratch i =>
    intro p h
    exact c.readStack p (work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p h))


theorem out_child {base : Val} (c : Invocation base) (o : Destination) :
    (layout c.cpu).child.Disjoint (fullRegion (o.address (layout c.cpu))) := by
  intro p h
  cases o with
  | scratch i => exact child_operand c (.scratch i) p h
  | result i =>
    exact (valid_layout c).childOut p ⟨h.1, coefficient_inside c.outputValid i p h.2⟩

theorem out_alias {base : Val} (c : Invocation base) (o : Destination) (a : Operand)
    (prepared : ∀ j, o = .result j → ∃ i, a = .scratch i) :
    o.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fullRegion (o.address (layout c.cpu))).Disjoint (fullRegion (a.address (layout c.cpu))) := by
  cases o with
  | scratch i => exact operand_alias c i a
  | result j =>
    obtain ⟨i, rfl⟩ := prepared j rfl
    refine .inr (fun p h => (valid_layout c).workOut p
      ⟨Crypto.BlsFp12Square.work_inside (valid_layout c) i p h.2, coefficient_inside c.outputValid j p h.1⟩)

theorem lane_bound {m : Arm64.Memory} {p : Val} (h : (readFp6 m p).canonical) (i : Fin 3) :
    (readFp2 m (coefficientRegion p i).base).canonical := by
  obtain ⟨a, b, c⟩ := h
  fin_cases i
  · exact a
  · exact b
  · exact c

namespace Add

open Crypto.BlsFp6Add.X86_64 (Boundary destination left right outerLink)

set_option maxRecDepth 30000
set_option maxHeartbeats 5500000

private theorem code_sizes :
    0 < Crypto.Keccak256.byteLength (BlsFp6Add.X86_64.Image.quadratic.bytes) ∧
    0 < Crypto.Keccak256.byteLength (BlsFp6Add.X86_64.Image.coefficient.bytes) ∧
    BlsFp2Add.X86_64.callOffset false + 5 < Crypto.Keccak256.byteLength (BlsFp6Add.X86_64.Image.quadratic.bytes) ∧
    BlsFp2Add.X86_64.callOffset true + 5 < Crypto.Keccak256.byteLength (BlsFp6Add.X86_64.Image.quadratic.bytes) := by
  decide +kernel

private theorem resume_sizes (lane : Fin 3) :
    BlsFp6Add.X86_64.callOffset lane + 5 < Crypto.Keccak256.byteLength (BlsFp6Add.X86_64.Image.wrapper.bytes) := by
  fin_cases lane <;> decide +kernel

private theorem call_addresses {s : Cpu} {auth : Authority} (mapped : BlsFp6Add.X86_64.Placed s s auth) :
    canonical (BlsFp6Add.X86_64.calleeAddr s.rip) = true ∧
    canonical (BlsFp2Add.X86_64.calleeAddr (BlsFp6Add.X86_64.calleeAddr s.rip)) = true ∧
    canonical (BlsFp2Add.X86_64.resume (BlsFp6Add.X86_64.calleeAddr s.rip) false) = true ∧
    canonical (BlsFp2Add.X86_64.resume (BlsFp6Add.X86_64.calleeAddr s.rip) true) = true ∧
    (∀ lane, canonical (BlsFp6Add.X86_64.resume s.rip lane) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have yes := ((mapped.code .quadratic).code 0 code_sizes.1).1
    simpa only [BlsFp6Add.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using yes
  · have yes := ((mapped.code .coefficient).code 0 code_sizes.2.1).1
    simpa only [BlsFp6Add.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using yes
  · exact ((mapped.code .quadratic).code (BlsFp2Add.X86_64.callOffset false + 5) code_sizes.2.2.1).1
  · exact ((mapped.code .quadratic).code (BlsFp2Add.X86_64.callOffset true + 5) code_sizes.2.2.2).1
  · intro lane
    exact ((mapped.code .wrapper).code (BlsFp6Add.X86_64.callOffset lane + 5)
      (resume_sizes lane)).1

private theorem child_address {outer s : Cpu} (pc : s.rip = (anchor outer .add).rip)
    (i : BlsFp6Add.X86_64.Image) : i.address s = (Image.addition i).addr outer := by
  cases i <;> simp [Image.addr, BlsFp6Add.X86_64.Image.address, BlsFp6Add.X86_64.calleeAddr,
    BlsFp2Add.X86_64.calleeAddr, pc]

private theorem child_placement {outer s : Cpu} {auth : Authority}
    (placed : Placed outer s auth) (pc : s.rip = (anchor outer .add).rip) :
    BlsFp6Add.X86_64.Placed s s auth := by
  constructor
  · intro i
    rw [child_address pc]
    exact placed.image (.addition i)
  · intro i
    rw [child_address pc]
    exact placed.exec (.addition i)

theorem child_boundary {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s ⟨d, .add a b⟩)
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    (scratchA : ∀ j, d = .result j → ∃ i, a = .scratch i) (scratchB : ∀ j, d = .result j → ∃ i, b = .scratch i) :
    BlsFp6Add.X86_64.Boundary s := by
  have pc : s.rip = (anchor c.cpu .add).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Add.X86_64.stack s = slice (stack c.cpu) 1016 128 :=
    short_stack_eq c here.stack 128 1016 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := add_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second b rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Add.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 1016+128 ≤ 1152) (by decide) (short ▸ h)
  have addressCheck := call_addresses mapped
  refine {
    live := here.live
    target := addressCheck.1
    fpTarget := addressCheck.2.1
    fpReturnLow := addressCheck.2.2.1
    fpReturnHigh := addressCheck.2.2.2.1
    resumeCanonical := addressCheck.2.2.2.2
    returnCanonical := here.returnCanonical
    dstValid := dst.symm ▸ out_valid c d
    leftValid := leftEq.symm ▸ operand_valid (valid_layout c) a
    rightValid := rightEq.symm ▸ operand_valid (valid_layout c) b
    stackValid := short.symm ▸ slice_valid _ _ _ c.stackValid (by change 1016+128 ≤ 2072; decide) (by decide)
    constantsValid := table.symm ▸ short_pool_valid c
    outerLinkValid := ret.symm ▸ short_link_valid c
    separateLeft := fun p h => child_operand c a p ⟨inChild p h.1, leftEq ▸ h.2⟩
    separateRight := fun p h => child_operand c b p ⟨inChild p h.1, rightEq ▸ h.2⟩
    separateOutput := fun p h => out_child c d p ⟨inChild p h.1, dst ▸ h.2⟩
    separateTable := fun p h => c.stackPool p ⟨child_inside c p (inChild p h.1), short_pool_inside c p (table ▸ h.2)⟩
    separateReturn := ?_
    outputTable := ?_
    outputReturn := fun p h => out_child c d p ⟨child_link_inside c p (ret ▸ h.2), dst ▸ h.1⟩
    aliasLeft := ?_
    aliasRight := ?_
    leftCanonical := ?_
    rightCanonical := ?_
    modulus := ?_
  }
  · rw [short, ret]
    exact slices_disjoint _ 1016 128 1144 8 c.stackValid (by decide)
      (by change 1144+8 ≤ 2072; decide) (by decide) (by decide)
  · intro p h
    have inPool := short_pool_inside c p (table ▸ h.2)
    rcases out_inside c d p (dst ▸ h.1) with stackHit | resultHit
    · exact c.stackPool p ⟨stackHit, inPool⟩
    · exact c.outputPool p ⟨resultHit, inPool⟩
  · rw [dst, leftEq]; exact out_alias c d a scratchA
  · rw [dst, rightEq]; exact out_alias c d b scratchB
  · intro i; rw [leftEq]; exact lane_bound ca i
  · intro i; rw [rightEq]; exact lane_bound cb i
  · rw [table]
    change readWords (byteView s.mem) ((pool c.cpu).base + 0#64) = _
    rw [BitVec.add_zero]
    exact ctx.modulus

theorem checked_grants {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s c.authority) (here : Located c.cpu s ⟨d, .add a b⟩) :
    BlsFp6Add.X86_64.Placed s s c.authority ∧ BlsFp6Add.X86_64.Grants s c.authority := by
  have pc : s.rip = (anchor c.cpu .add).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Add.X86_64.stack s = slice (stack c.cpu) 1016 128 :=
    short_stack_eq c here.stack 128 1016 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := add_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second b rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Add.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 1016+128 ≤ 1152) (by decide) (short ▸ h)
  exact ⟨mapped, {
    left := leftEq.symm ▸ operand_read c a
    right := rightEq.symm ▸ operand_read c b
    pool := fun p h => c.readPool p (short_pool_inside c p (table ▸ h))
    stackRead := fun p h => c.readStack p (child_inside c p (inChild p h))
    stackWrite := fun p h => c.writeStack p (child_inside c p (inChild p h))
    resultWrite := dst.symm ▸ out_write c d
    resultRead := dst.symm ▸ out_read c d
    outer := fun p h => c.readStack p (child_inside c p (child_link_inside c p (ret ▸ h)))
  }⟩

attribute [local irreducible] BlsFp6Add.X86_64.fullRun

theorem execute {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s ⟨d, .add a b⟩)
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    (scratchA : ∀ j, d = .result j → ∃ i, a = .scratch i) (scratchB : ∀ j, d = .result j → ∃ i, b = .scratch i) :
    ∃ trace : BlsFp6Add.X86_64.Trace, Path c.cpu c.authority s trace.events (BlsFp6Add.X86_64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Add.X86_64.fullRun s) ⟨d, .add a b⟩ ∧
      BlsFp6Add.X86_64.Routes s c.authority trace ∧ Boundary s := by
  have bnd := child_boundary c d a b placed ctx here ca cb scratchA scratchB
  obtain ⟨mapped, grants⟩ := checked_grants c d a b placed here
  have pc : s.rip = (anchor c.cpu .add).rip := here.pc
  have addr := child_address pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second b rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have short : BlsFp6Add.X86_64.stack s = slice (stack c.cpu) 1016 128 :=
    short_stack_eq c here.stack 128 1016 (by decide)
  have inChild (p : Val) (h : (BlsFp6Add.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 1016+128 ≤ 1152) (by decide) (short ▸ h)
  obtain ⟨trace, routes, run⟩ := BlsFp6Add.X86_64.run s bnd mapped grants
  have linked : Path c.cpu c.authority s trace.events (BlsFp6Add.X86_64.fullRun s) := by
    simpa only [List.append_nil] using Path.addition addr run (.nil _)
  have native := BlsFp6Add.X86_64.serial s bnd
  refine ⟨trace, linked, ⟨⟨?_, ?_⟩, native.pc, native.sp, native.live, native.restored⟩, routes, bnd⟩
  · have val := BlsFp6Add.X86_64.serial_reference s bnd
    change (readFp6 (byteView (BlsFp6Add.X86_64.fullRun s).mem) (d.address (layout c.cpu))).values =
      fromFp6 (Operation.evaluate (read (layout c.cpu) (byteView s.mem)) (.add a b))
    simp only [Operation.evaluate, read]
    rw [value_add _ _ ca cb]
    unfold BlsFp6Add.X86_64.leftInput BlsFp6Add.X86_64.rightInput at val
    rw [dst, leftEq, rightEq] at val
    exact val
  · intro p noChild noOutput
    exact congrArg (fun v => some (none, v)) (native.frame p (fun h => noOutput (dst ▸ h))
      (fun h => noChild (inChild p h)))

end Add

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

private theorem child_address {outer s : Cpu} (pc : s.rip = (anchor outer .subtract).rip)
    (i : BlsFp6Sub.X86_64.Image) : i.address s = (Image.subtract i).addr outer := by
  cases i <;> simp [Image.addr, BlsFp6Sub.X86_64.Image.address, BlsFp6Sub.X86_64.calleeAddr,
    BlsFp2Sub.X86_64.calleeAddr, pc]

private theorem child_placement {outer s : Cpu} {auth : Authority}
    (placed : Placed outer s auth) (pc : s.rip = (anchor outer .subtract).rip) :
    BlsFp6Sub.X86_64.Placed s s auth := by
  constructor
  · intro i
    rw [child_address pc]
    exact placed.image (.subtract i)
  · intro i
    rw [child_address pc]
    exact placed.exec (.subtract i)

theorem child_boundary {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s ⟨d, .subtract a b⟩)
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    (scratchA : ∀ j, d = .result j → ∃ i, a = .scratch i) (scratchB : ∀ j, d = .result j → ∃ i, b = .scratch i) :
    BlsFp6Sub.X86_64.Boundary s := by
  have pc : s.rip = (anchor c.cpu .subtract).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Sub.X86_64.stack s = slice (stack c.cpu) 1016 128 :=
    short_stack_eq c here.stack 128 1016 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := subtract_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second b rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 1016+128 ≤ 1152) (by decide) (short ▸ h)
  have addressCheck := call_addresses mapped
  refine {
    live := here.live
    target := addressCheck.1
    fpTarget := addressCheck.2.1
    fpReturnLow := addressCheck.2.2.1
    fpReturnHigh := addressCheck.2.2.2.1
    resumeCanonical := addressCheck.2.2.2.2
    returnCanonical := here.returnCanonical
    dstValid := dst.symm ▸ out_valid c d
    leftValid := leftEq.symm ▸ operand_valid (valid_layout c) a
    rightValid := rightEq.symm ▸ operand_valid (valid_layout c) b
    stackValid := short.symm ▸ slice_valid _ _ _ c.stackValid (by change 1016+128 ≤ 2072; decide) (by decide)
    constantsValid := table.symm ▸ short_pool_valid c
    outerLinkValid := ret.symm ▸ short_link_valid c
    separateLeft := fun p h => child_operand c a p ⟨inChild p h.1, leftEq ▸ h.2⟩
    separateRight := fun p h => child_operand c b p ⟨inChild p h.1, rightEq ▸ h.2⟩
    separateOutput := fun p h => out_child c d p ⟨inChild p h.1, dst ▸ h.2⟩
    separateTable := fun p h => c.stackPool p ⟨child_inside c p (inChild p h.1), short_pool_inside c p (table ▸ h.2)⟩
    separateReturn := ?_
    outputTable := ?_
    outputReturn := fun p h => out_child c d p ⟨child_link_inside c p (ret ▸ h.2), dst ▸ h.1⟩
    aliasLeft := ?_
    aliasRight := ?_
    leftCanonical := ?_
    rightCanonical := ?_
    modulus := ?_
  }
  · rw [short, ret]
    exact slices_disjoint _ 1016 128 1144 8 c.stackValid (by decide)
      (by change 1144+8 ≤ 2072; decide) (by decide) (by decide)
  · intro p h
    have inPool := short_pool_inside c p (table ▸ h.2)
    rcases out_inside c d p (dst ▸ h.1) with stackHit | resultHit
    · exact c.stackPool p ⟨stackHit, inPool⟩
    · exact c.outputPool p ⟨resultHit, inPool⟩
  · rw [dst, leftEq]; exact out_alias c d a scratchA
  · rw [dst, rightEq]; exact out_alias c d b scratchB
  · intro i; rw [leftEq]; exact lane_bound ca i
  · intro i; rw [rightEq]; exact lane_bound cb i
  · rw [table]
    change readWords (byteView s.mem) ((pool c.cpu).base + 0#64) = _
    rw [BitVec.add_zero]
    exact ctx.modulus

theorem checked_grants {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s c.authority) (here : Located c.cpu s ⟨d, .subtract a b⟩) :
    BlsFp6Sub.X86_64.Placed s s c.authority ∧ BlsFp6Sub.X86_64.Grants s c.authority := by
  have pc : s.rip = (anchor c.cpu .subtract).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Sub.X86_64.stack s = slice (stack c.cpu) 1016 128 :=
    short_stack_eq c here.stack 128 1016 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := subtract_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second b rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 1016+128 ≤ 1152) (by decide) (short ▸ h)
  exact ⟨mapped, {
    left := leftEq.symm ▸ operand_read c a
    right := rightEq.symm ▸ operand_read c b
    pool := fun p h => c.readPool p (short_pool_inside c p (table ▸ h))
    stackRead := fun p h => c.readStack p (child_inside c p (inChild p h))
    stackWrite := fun p h => c.writeStack p (child_inside c p (inChild p h))
    resultWrite := dst.symm ▸ out_write c d

    outer := fun p h => c.readStack p (child_inside c p (child_link_inside c p (ret ▸ h)))
  }⟩

attribute [local irreducible] BlsFp6Sub.X86_64.fullRun

theorem execute {base : Val} (c : Invocation base) {s : Cpu} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s ⟨d, .subtract a b⟩)
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    (scratchA : ∀ j, d = .result j → ∃ i, a = .scratch i) (scratchB : ∀ j, d = .result j → ∃ i, b = .scratch i) :
    ∃ trace : BlsFp6Sub.X86_64.Trace, Path c.cpu c.authority s trace.events (BlsFp6Sub.X86_64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Sub.X86_64.fullRun s) ⟨d, .subtract a b⟩ ∧
      BlsFp6Sub.X86_64.Routes s c.authority trace ∧ Boundary s := by
  have bnd := child_boundary c d a b placed ctx here ca cb scratchA scratchB
  obtain ⟨mapped, grants⟩ := checked_grants c d a b placed here
  have pc : s.rip = (anchor c.cpu .subtract).rip := here.pc
  have addr := child_address pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second b rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have short : BlsFp6Sub.X86_64.stack s = slice (stack c.cpu) 1016 128 :=
    short_stack_eq c here.stack 128 1016 (by decide)
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 1016+128 ≤ 1152) (by decide) (short ▸ h)
  obtain ⟨trace, routes, run⟩ := BlsFp6Sub.X86_64.run s bnd mapped grants
  have linked : Path c.cpu c.authority s trace.events (BlsFp6Sub.X86_64.fullRun s) := by
    simpa only [List.append_nil] using Path.subtract addr run (.nil _)
  have native := BlsFp6Sub.X86_64.serial s bnd
  refine ⟨trace, linked, ⟨⟨?_, ?_⟩, native.pc, native.sp, native.live, native.restored⟩, routes, bnd⟩
  · have val := BlsFp6Sub.X86_64.serial_reference s bnd
    change (readFp6 (byteView (BlsFp6Sub.X86_64.fullRun s).mem) (d.address (layout c.cpu))).values =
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

end Crypto.BlsFp12Square.X86_64
