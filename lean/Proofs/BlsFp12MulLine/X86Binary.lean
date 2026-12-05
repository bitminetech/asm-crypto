import Proofs.BlsFp12MulLine.X86Pool
import Proofs.BlsFp6Add.X86Run
import Proofs.BlsFp6Add.X86Return
import Proofs.BlsFp6Sub.X86Run
import Proofs.BlsFp6Sub.X86Return

namespace Crypto.BlsFp12MulLine.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.X86_64 (byteView Event)
open Crypto.BlsFp6Neg (fullRegion readFp6 readFp2 coefficientRegion)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

theorem short_link_valid {base : Val} (c : Invocation base) : (childLink c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change 312+8 ≤ 1720; decide) (by decide)

theorem short_stack_eq {base : Val} (c : Invocation base) {s : Cpu}
    (sp : s.regs.get .rsp = (layout c.cpu).scratch - 8#64) (n start : Nat)
    (fit : BitVec.ofNat 64 start + BitVec.ofNat 64 n = 312#64) :
    (⟨s.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = slice (stack c.cpu) start n := by
  change (⟨s.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) =
    ⟨c.cpu.regs.get .rsp - 1720#64 + BitVec.ofNat 64 start, n⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p n)
  change c.cpu.regs.get .rsp - 1400#64 - 8#64 - BitVec.ofNat 64 n = _
  bv_omega

theorem short_stack_inside {base : Val} (c : Invocation base) (p : Val) {start n : Nat}
    (fit : start + n ≤ 320) (small : 0 < n) :
    (slice (stack c.cpu) start n).Contains p → (layout c.cpu).child.Contains p := by
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 ≤ 1720; decide) (by decide)
  have eq : slice (stack c.cpu) start n = slice (layout c.cpu).child start n := rfl
  rw [eq]
  exact slice_inside _ _ _ valid fit small p

theorem short_pool_valid {base : Val} (c : Invocation base) : (shortPool c.cpu).Valid :=
  slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)

theorem wide_held {base : Val} (c : Invocation base) (a : Fp6Slot) (p : Val) :
    (fullRegion (a.address (layout c.cpu))).Contains p →
      (stack c.cpu).Contains p ∨ (layout c.cpu).stateRegion.Contains p := by
  intro hit
  have held := a.inside (valid_layout c) p hit
  cases a with
  | accumulator i => exact .inr held
  | scratch i => exact .inl (work_inside c p held)

theorem wide_read {base : Val} (c : Invocation base) (a : Fp6Slot) :
    Read (fullRegion (a.address (layout c.cpu))) c.authority :=
  fun p h => (wide_held c a p h).elim (c.readStack p) (c.readState p)

theorem wide_write {base : Val} (c : Invocation base) (a : Fp6Slot) :
    Write (fullRegion (a.address (layout c.cpu))) c.authority :=
  fun p h => (wide_held c a p h).elim (c.writeStack p) (c.writeState p)

theorem lane_bound {m : Arm64.Memory} {p : Val} (h : (readFp6 m p).canonical) (i : Fin 3) :
    (readFp2 m (coefficientRegion p i).base).canonical := by
  obtain ⟨a, b, c⟩ := h
  fin_cases i
  · exact a
  · exact b
  · exact c

namespace Add6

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

private theorem child_address {outer s : Cpu} (pc : s.rip = (anchor outer .add6).rip)
    (i : BlsFp6Add.X86_64.Image) : i.address s = (Image.addition6 i).addr outer := by
  cases i <;> simp [Image.addr, BlsFp6Add.X86_64.Image.address, BlsFp6Add.X86_64.calleeAddr,
    BlsFp2Add.X86_64.calleeAddr, pc]

private theorem child_placement {outer s : Cpu} {auth : Authority}
    (placed : Placed outer s auth) (pc : s.rip = (anchor outer .add6).rip) :
    BlsFp6Add.X86_64.Placed s s auth := by
  constructor
  · intro i
    rw [child_address pc]
    exact placed.image (.addition6 i)
  · intro i
    rw [child_address pc]
    exact placed.exec (.addition6 i)

theorem child_boundary {base : Val} (c : Invocation base) {s : Cpu} (d a b : Fp6Slot)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s (.fp6 d (.add a b)))
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    :
    BlsFp6Add.X86_64.Boundary s := by
  have pc : s.rip = (anchor c.cpu .add6).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Add.X86_64.stack s = slice (stack c.cpu) 184 128 :=
    short_stack_eq c here.stack 128 184 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := add_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second (b.operand 0) rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Add.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 184+128 ≤ 320) (by decide) (short ▸ h)
  have addressCheck := call_addresses mapped
  refine {
    live := here.live
    target := addressCheck.1
    fpTarget := addressCheck.2.1
    fpReturnLow := addressCheck.2.2.1
    fpReturnHigh := addressCheck.2.2.2.1
    resumeCanonical := addressCheck.2.2.2.2
    returnCanonical := here.returnCanonical
    dstValid := dst.symm ▸ d.valid (valid_layout c)
    leftValid := leftEq.symm ▸ a.valid (valid_layout c)
    rightValid := rightEq.symm ▸ b.valid (valid_layout c)
    stackValid := short.symm ▸ slice_valid _ _ _ c.stackValid (by change 184+128 ≤ 1720; decide) (by decide)
    constantsValid := table.symm ▸ short_pool_valid c
    outerLinkValid := ret.symm ▸ short_link_valid c
    separateLeft := fun p h => a.child_apart (valid_layout c) p ⟨inChild p h.1, leftEq ▸ h.2⟩
    separateRight := fun p h => b.child_apart (valid_layout c) p ⟨inChild p h.1, rightEq ▸ h.2⟩
    separateOutput := fun p h => d.child_apart (valid_layout c) p ⟨inChild p h.1, dst ▸ h.2⟩
    separateTable := fun p h => c.stackPool p ⟨child_inside c p (inChild p h.1), short_pool_inside c p (table ▸ h.2)⟩
    separateReturn := ?_
    outputTable := ?_
    outputReturn := fun p h => d.child_apart (valid_layout c) p ⟨child_link_inside c p (ret ▸ h.2), dst ▸ h.1⟩
    aliasLeft := ?_
    aliasRight := ?_
    leftCanonical := ?_
    rightCanonical := ?_
    modulus := ?_
  }
  · rw [short, ret]
    exact slices_disjoint _ 184 128 312 8 c.stackValid (by decide)
      (by change 312+8 ≤ 1720; decide) (by decide) (by decide)
  · intro p h
    have inPool := short_pool_inside c p (table ▸ h.2)
    rcases wide_held c d p (dst ▸ h.1) with stackHit | resultHit
    · exact c.stackPool p ⟨stackHit, inPool⟩
    · exact c.statePool p ⟨resultHit, inPool⟩
  · rw [dst, leftEq]; exact Fp6Slot.alias (valid_layout c) d a
  · rw [dst, rightEq]; exact Fp6Slot.alias (valid_layout c) d b
  · intro i; rw [leftEq]; exact lane_bound ca i
  · intro i; rw [rightEq]; exact lane_bound cb i
  · rw [table]
    change readWords (byteView s.mem) ((pool c.cpu).base + 0#64) = _
    rw [BitVec.add_zero]
    exact ctx.modulus

theorem checked_grants {base : Val} (c : Invocation base) {s : Cpu} (d a b : Fp6Slot)
    (placed : Placed c.cpu s c.authority) (here : Located c.cpu s (.fp6 d (.add a b))) :
    BlsFp6Add.X86_64.Placed s s c.authority ∧ BlsFp6Add.X86_64.Grants s c.authority := by
  have pc : s.rip = (anchor c.cpu .add6).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Add.X86_64.stack s = slice (stack c.cpu) 184 128 :=
    short_stack_eq c here.stack 128 184 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := add_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second (b.operand 0) rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Add.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 184+128 ≤ 320) (by decide) (short ▸ h)
  exact ⟨mapped, {
    left := leftEq.symm ▸ wide_read c a
    right := rightEq.symm ▸ wide_read c b
    pool := fun p h => c.readPool p (short_pool_inside c p (table ▸ h))
    stackRead := fun p h => c.readStack p (child_inside c p (inChild p h))
    stackWrite := fun p h => c.writeStack p (child_inside c p (inChild p h))
    resultWrite := dst.symm ▸ wide_write c d
    resultRead := dst.symm ▸ wide_read c d
    outer := fun p h => c.readStack p (child_inside c p (child_link_inside c p (ret ▸ h)))
  }⟩

attribute [local irreducible] BlsFp6Add.X86_64.fullRun

theorem execute {base : Val} (c : Invocation base) {s : Cpu} (d a b : Fp6Slot)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s (.fp6 d (.add a b)))
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    :
    ∃ trace : BlsFp6Add.X86_64.Trace, Path c.cpu c.authority s trace.events (BlsFp6Add.X86_64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Add.X86_64.fullRun s) (.fp6 d (.add a b)) ∧
      BlsFp6Add.X86_64.Routes s c.authority trace ∧ Boundary s := by
  have bnd := child_boundary c d a b placed ctx here ca cb
  obtain ⟨mapped, grants⟩ := checked_grants c d a b placed here
  have pc : s.rip = (anchor c.cpu .add6).rip := here.pc
  have addr := child_address pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second (b.operand 0) rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have short : BlsFp6Add.X86_64.stack s = slice (stack c.cpu) 184 128 :=
    short_stack_eq c here.stack 128 184 (by decide)
  have inChild (p : Val) (h : (BlsFp6Add.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 184+128 ≤ 320) (by decide) (short ▸ h)
  obtain ⟨trace, routes, run⟩ := BlsFp6Add.X86_64.run s bnd mapped grants
  have linked : Path c.cpu c.authority s trace.events (BlsFp6Add.X86_64.fullRun s) := by
    simpa only [List.append_nil] using Path.addition6 addr run (.nil _)
  have native := BlsFp6Add.X86_64.serial s bnd
  refine ⟨trace, linked, ⟨⟨?_, ?_⟩, native.pc, native.sp, native.live, native.restored⟩, routes, bnd⟩
  · have val := BlsFp6Add.X86_64.serial_reference s bnd
    refine ⟨read6 (layout c.cpu) (byteView s.mem) a + read6 (layout c.cpu) (byteView s.mem) b, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · change (readFp6 (byteView (BlsFp6Add.X86_64.fullRun s).mem) (d.address (layout c.cpu))).values = _
      change _ = fromFp6 (toFp6 (readFp6 (byteView s.mem) (a.address (layout c.cpu))).bytes +
        toFp6 (readFp6 (byteView s.mem) (b.address (layout c.cpu))).bytes)
      rw [value_add _ _ ca cb]
      unfold BlsFp6Add.X86_64.leftInput BlsFp6Add.X86_64.rightInput at val
      rw [dst, leftEq, rightEq] at val
      exact val
  · intro p noChild noOutput
    change ¬(fullRegion (d.address (layout c.cpu))).Contains p at noOutput
    exact congrArg (fun v => some (none, v)) (native.frame p (fun h => noOutput (dst ▸ h))
      (fun h => noChild (inChild p h)))

end Add6

namespace Sub6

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

private theorem child_address {outer s : Cpu} (pc : s.rip = (anchor outer .subtract6).rip)
    (i : BlsFp6Sub.X86_64.Image) : i.address s = (Image.subtract6 i).addr outer := by
  cases i <;> simp [Image.addr, BlsFp6Sub.X86_64.Image.address, BlsFp6Sub.X86_64.calleeAddr,
    BlsFp2Sub.X86_64.calleeAddr, pc]

private theorem child_placement {outer s : Cpu} {auth : Authority}
    (placed : Placed outer s auth) (pc : s.rip = (anchor outer .subtract6).rip) :
    BlsFp6Sub.X86_64.Placed s s auth := by
  constructor
  · intro i
    rw [child_address pc]
    exact placed.image (.subtract6 i)
  · intro i
    rw [child_address pc]
    exact placed.exec (.subtract6 i)

theorem child_boundary {base : Val} (c : Invocation base) {s : Cpu} (d a b : Fp6Slot)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s (.fp6 d (.subtract a b)))
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    :
    BlsFp6Sub.X86_64.Boundary s := by
  have pc : s.rip = (anchor c.cpu .subtract6).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Sub.X86_64.stack s = slice (stack c.cpu) 184 128 :=
    short_stack_eq c here.stack 128 184 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := subtract_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second (b.operand 0) rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 184+128 ≤ 320) (by decide) (short ▸ h)
  have addressCheck := call_addresses mapped
  refine {
    live := here.live
    target := addressCheck.1
    fpTarget := addressCheck.2.1
    fpReturnLow := addressCheck.2.2.1
    fpReturnHigh := addressCheck.2.2.2.1
    resumeCanonical := addressCheck.2.2.2.2
    returnCanonical := here.returnCanonical
    dstValid := dst.symm ▸ d.valid (valid_layout c)
    leftValid := leftEq.symm ▸ a.valid (valid_layout c)
    rightValid := rightEq.symm ▸ b.valid (valid_layout c)
    stackValid := short.symm ▸ slice_valid _ _ _ c.stackValid (by change 184+128 ≤ 1720; decide) (by decide)
    constantsValid := table.symm ▸ short_pool_valid c
    outerLinkValid := ret.symm ▸ short_link_valid c
    separateLeft := fun p h => a.child_apart (valid_layout c) p ⟨inChild p h.1, leftEq ▸ h.2⟩
    separateRight := fun p h => b.child_apart (valid_layout c) p ⟨inChild p h.1, rightEq ▸ h.2⟩
    separateOutput := fun p h => d.child_apart (valid_layout c) p ⟨inChild p h.1, dst ▸ h.2⟩
    separateTable := fun p h => c.stackPool p ⟨child_inside c p (inChild p h.1), short_pool_inside c p (table ▸ h.2)⟩
    separateReturn := ?_
    outputTable := ?_
    outputReturn := fun p h => d.child_apart (valid_layout c) p ⟨child_link_inside c p (ret ▸ h.2), dst ▸ h.1⟩
    aliasLeft := ?_
    aliasRight := ?_
    leftCanonical := ?_
    rightCanonical := ?_
    modulus := ?_
  }
  · rw [short, ret]
    exact slices_disjoint _ 184 128 312 8 c.stackValid (by decide)
      (by change 312+8 ≤ 1720; decide) (by decide) (by decide)
  · intro p h
    have inPool := short_pool_inside c p (table ▸ h.2)
    rcases wide_held c d p (dst ▸ h.1) with stackHit | resultHit
    · exact c.stackPool p ⟨stackHit, inPool⟩
    · exact c.statePool p ⟨resultHit, inPool⟩
  · rw [dst, leftEq]; exact Fp6Slot.alias (valid_layout c) d a
  · rw [dst, rightEq]; exact Fp6Slot.alias (valid_layout c) d b
  · intro i; rw [leftEq]; exact lane_bound ca i
  · intro i; rw [rightEq]; exact lane_bound cb i
  · rw [table]
    change readWords (byteView s.mem) ((pool c.cpu).base + 0#64) = _
    rw [BitVec.add_zero]
    exact ctx.modulus

theorem checked_grants {base : Val} (c : Invocation base) {s : Cpu} (d a b : Fp6Slot)
    (placed : Placed c.cpu s c.authority) (here : Located c.cpu s (.fp6 d (.subtract a b))) :
    BlsFp6Sub.X86_64.Placed s s c.authority ∧ BlsFp6Sub.X86_64.Grants s c.authority := by
  have pc : s.rip = (anchor c.cpu .subtract6).rip := here.pc
  have addr := child_address pc
  have mapped := child_placement placed pc
  have short : BlsFp6Sub.X86_64.stack s = slice (stack c.cpu) 184 128 :=
    short_stack_eq c here.stack 128 184 (by decide)
  have ret : outerLink s = childLink c.cpu := child_link_eq c here.stack
  have table := subtract_pool pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second (b.operand 0) rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 184+128 ≤ 320) (by decide) (short ▸ h)
  exact ⟨mapped, {
    left := leftEq.symm ▸ wide_read c a
    right := rightEq.symm ▸ wide_read c b
    pool := fun p h => c.readPool p (short_pool_inside c p (table ▸ h))
    stackRead := fun p h => c.readStack p (child_inside c p (inChild p h))
    stackWrite := fun p h => c.writeStack p (child_inside c p (inChild p h))
    resultWrite := dst.symm ▸ wide_write c d

    outer := fun p h => c.readStack p (child_inside c p (child_link_inside c p (ret ▸ h)))
  }⟩

attribute [local irreducible] BlsFp6Sub.X86_64.fullRun

theorem execute {base : Val} (c : Invocation base) {s : Cpu} (d a b : Fp6Slot)
    (placed : Placed c.cpu s c.authority) (ctx : Context c.cpu s)
    (here : Located c.cpu s (.fp6 d (.subtract a b)))
    (ca : (readFp6 (byteView s.mem) (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 (byteView s.mem) (b.address (layout c.cpu))).canonical)
    :
    ∃ trace : BlsFp6Sub.X86_64.Trace, Path c.cpu c.authority s trace.events (BlsFp6Sub.X86_64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Sub.X86_64.fullRun s) (.fp6 d (.subtract a b)) ∧
      BlsFp6Sub.X86_64.Routes s c.authority trace ∧ Boundary s := by
  have bnd := child_boundary c d a b placed ctx here ca cb
  obtain ⟨mapped, grants⟩ := checked_grants c d a b placed here
  have pc : s.rip = (anchor c.cpu .subtract6).rip := here.pc
  have addr := child_address pc
  have leftEq : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion here.first
  have rightEq : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (here.second (b.operand 0) rfl)
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion here.output
  have short : BlsFp6Sub.X86_64.stack s = slice (stack c.cpu) 184 128 :=
    short_stack_eq c here.stack 128 184 (by decide)
  have inChild (p : Val) (h : (BlsFp6Sub.X86_64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    short_stack_inside c p (by decide : 184+128 ≤ 320) (by decide) (short ▸ h)
  obtain ⟨trace, routes, run⟩ := BlsFp6Sub.X86_64.run s bnd mapped grants
  have linked : Path c.cpu c.authority s trace.events (BlsFp6Sub.X86_64.fullRun s) := by
    simpa only [List.append_nil] using Path.subtract6 addr run (.nil _)
  have native := BlsFp6Sub.X86_64.serial s bnd
  refine ⟨trace, linked, ⟨⟨?_, ?_⟩, native.pc, native.sp, native.live, native.restored⟩, routes, bnd⟩
  · have val := BlsFp6Sub.X86_64.serial_reference s bnd
    refine ⟨read6 (layout c.cpu) (byteView s.mem) a - read6 (layout c.cpu) (byteView s.mem) b, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · change (readFp6 (byteView (BlsFp6Sub.X86_64.fullRun s).mem) (d.address (layout c.cpu))).values = _
      change _ = fromFp6 (toFp6 (readFp6 (byteView s.mem) (a.address (layout c.cpu))).bytes -
        toFp6 (readFp6 (byteView s.mem) (b.address (layout c.cpu))).bytes)
      rw [value_sub _ _ ca cb]
      unfold BlsFp6Sub.X86_64.leftInput BlsFp6Sub.X86_64.rightInput at val
      rw [dst, leftEq, rightEq] at val
      exact val
  · intro p noChild noOutput
    change ¬(fullRegion (d.address (layout c.cpu))).Contains p at noOutput
    exact congrArg (fun v => some (none, v)) (native.frame p (fun h => noOutput (dst ▸ h))
      (fun h => noChild (inChild p h)))

end Sub6

end Crypto.BlsFp12MulLine.X86_64
