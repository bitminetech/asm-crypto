import Proofs.Ed25519Verify.X86HashStage
import Proofs.Ed25519Sign.X86Reduction

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_valid regionSlice_valid regionSlices_disjoint stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64.Encode (CodeResources)
open Crypto.Ed25519.Sign.X86_64 (Replay readWord_slice)
open Crypto.X86_64 (Event savedReg)
open Crypto.Ed25519.ScalarReduce.X86_64
  (Text inputRegion outputRegion scratchRegion linkRegion poolRegion scopeAt
    wholeEvents whole_events_public whole_event_length family afterReturn result_from_schedule SamePublic)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.X86_64.Standard (Invocation clipped Result)
open Crypto.Ed25519.ScalarMul.X86_64 (Readable)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 450000


def reduceBase (base : Val) := Stage.reduce.address base

theorem reductionRegions {base root s t} (call : EnteredStage .reduce base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64) :
    scratchRegion t = regionSlice (frame root) 928 240 ∧
    linkRegion t = regionSlice (frame root) 1168 8 ∧
    inputRegion t = regionSlice (frame root) 1560 64 ∧
    outputRegion t = regionSlice (frame root) 1624 32 := by
  let sp := root.regs.get .rsp
  have input : t.regs.get .rdi = s.regs.get .rsp + 384#64 := congrArg Prod.fst call.args
  have output : t.regs.get .rsi = s.regs.get .rsp + 448#64 := congrArg (fun a => a.2.1) call.args
  have slice (off len : Nat) (within : off ≤ 1840) :
      regionSlice (frame root) off len = ⟨sp - BitVec.ofNat 64 (1840 - off), len⟩ :=
    stackRegion_slice _ _ _ _ within
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scratchRegion, call.sp, outerSP, slice 928 240 (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · rw [linkRegion, call.sp, outerSP, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · rw [inputRegion, input, outerSP, slice 1560 64 (by decide)]
    congr 1
    change sp - 664#64 + 384#64 = sp - 280#64
    bv_omega
  · rw [outputRegion, output, outerSP, slice 1624 32 (by decide)]
    congr 1
    change sp - 664#64 + 448#64 = sp - 216#64
    bv_omega

structure Resources (base : Val) (scope : BorrowScope) (physical : Authority) (s : Cpu) : Prop where
  code : ∀ text : Text, CodeResources scope physical s (text.address (reduceBase base)) text.bytes
  tableValid : (poolRegion (reduceBase base)).Valid
  tableOwned : ∀ p, (poolRegion (reduceBase base)).Contains p → scope.shared p
  tableRead : ∀ p, (poolRegion (reduceBase base)).Contains p → physical.readable p
  tableWords : ∀ i : Fin 17,
    s.mem.readSize .q ((poolRegion (reduceBase base)).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!
  tableAligned : (poolRegion (reduceBase base)).base.toNat % 8 = 0

theorem pool_layout (base : Val) : poolRegion (reduceBase base) = ⟨base + 0x1a60#64, 136⟩ := by
  simp only [poolRegion, reduceBase, Stage.address, Stage.target, BitVec.add_assoc]
  rfl

theorem Resources.transfer {base scope physical s t events}
    (c : Resources base scope physical s) (run : Replay scope s events t)
    (stable : ∀ p, scope.shared p → ¬scope.exclusive p) :
    Resources base scope physical t := by
  refine { c with code := fun text => (c.code text).transfer run stable, tableWords := ?_ }
  intro i
  have agree := readWord_slice (before := s) (after := t) c.tableValid (8 * Fin.val i : Nat)
    (by have := i.isLt; change 8 * Fin.val i + 8 ≤ 136; omega)
    (fun p h => run.frame p (stable p (c.tableOwned p h)))
  exact agree.trans (c.tableWords i)


structure ReductionStage (base : Val) (scope : BorrowScope) (root before child : Cpu) (physical : Authority) : Prop where
  frameInput : FrameInput scope root physical
  call : EnteredStage .reduce base before child
  outerSP : before.regs.get .rsp = root.regs.get .rsp - 664#64
  returnCanon : canonical (Stage.reduce.continuation base) = true
  text : Resources base scope physical child

def ReductionStage.native {base scope root before t physical}
    (r : ReductionStage base scope root before t physical) : Invocation (reduceBase base) := by
  have geom := reductionRegions r.call r.outerSP

  let stack := root.regs.get .rsp
  have frameValid : (frame root).Valid := stackRegion_valid _ _ r.frameInput.space
  have inside (off n : Nat) (fit : off + n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : (frame root).Contains p :=
    regionSlice_inside _ _ _ frameValid fit p h
  have owned (off n : Nat) (fit : off + n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    r.frameInput.own p (inside off n fit p h)
  have scratch := geom.1
  have link := geom.2.1
  have input := geom.2.2.1
  have output := geom.2.2.2
  have fi : 1560 + 64 ≤ 1840 := by decide
  have fo : 1624 + 32 ≤ 1840 := by decide
  have rd (off len : Nat) (fit : off + len ≤ 1840) :
      Readable (regionSlice (frame root) off len) physical :=
    ⟨regionSlice_valid _ _ _ frameValid fit, fun p h =>
      ⟨r.frameInput.canonical p (.inr (owned off len fit p h)),
       r.frameInput.read p (inside off len fit p h)⟩⟩
  have wr (off len : Nat) (fit : off + len ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off len).Contains p) :
      canonical p = true ∧ physical.writable p :=
    ⟨r.frameInput.canonical p (.inr (owned off len fit p h)),
     r.frameInput.write p (inside off len fit p h)⟩
  have away {region : Region} (held : ∀ p, region.Contains p → scope.shared p)
      (off len : Nat) (fit : off + len ≤ 1840) :
      (regionSlice (frame root) off len).Disjoint region :=
    fun p h => r.frameInput.separate p (held p h.2) (owned off len fit p h.1)
  have dis (i n j m : Nat) (sep : i+n ≤ j) (fit : j+m ≤ 1840) :
      (regionSlice (frame root) i n).Disjoint (regionSlice (frame root) j m) :=
    regionSlices_disjoint _ i n j m frameValid sep fit
  have spNat (off : Nat) (fit : off ≤ 1840) (len : Nat) :
      (regionSlice (frame root) off len).base.toNat + (1840 - off) = (root.regs.get .rsp).toNat := by
    rw [frame, show (⟨root.regs.get .rsp - 1840#64, 1840⟩ : Region) =
      Crypto.HMACSHA256.stackRegion (root.regs.get .rsp) 1840 from rfl, stackRegion_slice _ _ _ _ fit]
    exact frame_base_end _ _ (by have := r.frameInput.space; omega)
  refine {
    cpu := t
    authority := physical
    entry := r.call.address
    live := r.call.live
    code := fun routine => (r.text.code routine).bytes
    codeValid := fun routine => (r.text.code routine).valid
    codeAccess := fun routine p h => ⟨r.frameInput.canonical p (.inl ((r.text.code routine).owned p h)), (r.text.code routine).exec p h⟩
    pool := ⟨r.text.tableValid, fun p h => ⟨r.frameInput.canonical p (.inl (r.text.tableOwned p h)), r.text.tableRead p h⟩⟩
    poolWords := r.text.tableWords
    input := input.symm ▸ rd _ _ fi
    scratch := scratch.symm ▸ rd 928 240 (by decide)
    link := link.symm ▸ rd 1168 8 (by decide)
    outputValid := output.symm ▸ regionSlice_valid _ _ _ frameValid fo
    inputOutput := ?_
    scratchWrite := fun p h => wr 928 240 (by decide) p (scratch ▸ h)
    outputWrite := fun p h => wr _ _ fo p (output ▸ h)
    scratchInput := ?_
    scratchOutput := ?_
    scratchPool := scratch.symm ▸ away r.text.tableOwned 928 240 (by decide)
    scratchLink := ?_
    outputPool := output.symm ▸ away r.text.tableOwned _ _ fo
    outputLink := ?_
    outputCode := fun routine => output.symm ▸ away (r.text.code routine).owned _ _ fo
    scratchCode := fun routine => scratch.symm ▸ away (r.text.code routine).owned 928 240 (by decide)
    alignedStack := ?_, inputAligned := ?_, outputAligned := ?_
    poolAligned := r.text.tableAligned
    returnCanonical := ?_ }
  · rw [input, output]; exact dis _ _ _ _ (by decide) fo
  · rw [scratch, input]; exact dis _ _ _ _ (by decide) fi
  · rw [scratch, output]; exact dis _ _ _ _ (by decide) fo
  · rw [scratch, link]; exact dis _ _ _ _ (by decide) (by decide)
  · rw [output, link]
    exact fun p h => dis _ _ _ _ (by decide) fo p ⟨h.2, h.1⟩
  · have h := spNat 1168 (by decide) 8
    rw [← link] at h
    have a := r.frameInput.aligned
    change (t.regs.get .rsp).toNat + (1840 - 1168) = (root.regs.get .rsp).toNat at h
    omega
  · rw [input]
    have a := r.frameInput.aligned
    have h := spNat (1560) (by decide) 64
    omega
  · rw [output]
    have a := r.frameInput.aligned
    have h := spNat (1624) (by decide) 32
    omega
  · rw [r.call.link]
    exact r.returnCanon

attribute [local irreducible] afterReturn

theorem serialResult {base : Val} (c : Invocation base) :
    Result c (afterReturn base c.cpu) := by
  let small := clipped c
  obtain ⟨_, _, numeric⟩ := small.sum_words
  obtain ⟨_, _, body⟩ := small.final_run (small.sum_bounds numeric)
  obtain ⟨_, ret⟩ := body.return_run
  have erase (s : Cpu) (h : Crypto.Ed25519.ScalarReduce.X86_64.Result small {s with mem := s.mem}) :
      Crypto.Ed25519.ScalarReduce.X86_64.Result small s := by cases s; exact h
  let out := afterReturn base small.cpu
  have res := result_from_schedule small numeric body ret out.mem (KeepsBorrowed.refl _ _)
  exact erase out res


theorem ReductionStage.scopeRefines {base scope root before child physical}
    (r : ReductionStage base scope root before child physical) :
    (∀ p, (scopeAt (reduceBase base) child).protected p → scope.protected p) ∧
    (∀ p, (scopeAt (reduceBase base) child).exclusive p → scope.exclusive p) := by
  obtain ⟨scratch, link, input, output⟩ := reductionRegions r.call r.outerSP
  have frameValid : (frame root).Valid := stackRegion_valid _ _ r.frameInput.space
  have owned (off n : Nat) (fit : off + n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    r.frameInput.own p (regionSlice_inside _ _ _ frameValid fit p h)
  have write (p : Val) (h : (scopeAt (reduceBase base) child).exclusive p) : scope.exclusive p := by
    rcases h with h | h
    · exact owned 928 240 (by decide) p (scratch ▸ h)
    · exact owned 1624 32 (by decide) p (output ▸ h)
  refine ⟨?_, write⟩
  intro p h
  rcases h with (⟨r', h⟩ | h | h | ⟨h, _⟩) | h
  · exact .inl ((r.text.code r').owned p h)
  · exact .inl (r.text.tableOwned p h)
  · exact .inr (owned 1168 8 (by decide) p (link ▸ h))
  · exact .inr (owned 1560 64 (by decide) p (input ▸ h))
  · exact .inr (write p h)

structure ReduceCompleted {base scope root before child physical}
    (r : ReductionStage base scope root before child physical) (out : Cpu) : Prop where
  result : Result r.native out
  pc : out.rip = Stage.reduce.continuation base
  stack : out.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = before.regs.get (savedReg i)
  frame : ∀ p, ¬(regionSlice (frame root) 928 240).Contains p →
    ¬(regionSlice (frame root) 1624 32).Contains p → out.mem.read p = child.mem.read p

theorem reduction_serial {base scope root before child physical}
    (r : ReductionStage base scope root before child physical) :
    Replay scope child (wholeEvents (reduceBase base) child) (afterReturn (reduceBase base) child) ∧
      ReduceCompleted r (afterReturn (reduceBase base) child) := by
  let inner := (clipped r.native).permissions
  have auth : ScopedAuthority scope (clipped r.native).authority :=
    ⟨fun p h => r.scopeRefines.1 p (inner.read p h), fun p h => r.scopeRefines.2 p (inner.write p h),
      fun p h => r.scopeRefines.1 p (inner.exec p h)⟩
  have result := serialResult r.native
  have path := (clipped r.native).whole_observed
  have g := reductionRegions r.call r.outerSP
  refine ⟨Replay.ofLinked path auth (fun text => (r.text.code text).fetch), ⟨result,
    result.pc.trans r.call.link, ?_, fun i => (result.nonvolatile i).trans (r.call.saved i), ?_⟩⟩
  · rw [show (afterReturn (reduceBase base) child).regs.get .rsp = child.regs.get .rsp + 8#64 from result.stack]
    rw [r.call.sp, BitVec.sub_add_cancel]
  · intro p work dest
    exact path.keeps_unwritable p (fun write =>
      (inner.write p write).elim (fun h => work (g.1 ▸ h)) (fun h => dest (g.2.2.2 ▸ h)))

open Crypto.Ed25519.ScalarReduce.X86_64 (code) in
theorem reduction_pair {base scope root other s t u v left right}
    (a : ReductionStage base scope root s u left)
    (b : ReductionStage base scope other t v right)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ l r events, Replay scope u events l ∧ Replay scope v events r ∧
      events.length = code.length + 3 * ScalarMul.X86_64.code.length + ScalarAdd.X86_64.code.length ∧
      ReduceCompleted a l ∧ ReduceCompleted b r := by
  have arg1 : u.regs.get .rdi = v.regs.get .rdi := by
    change (X86_64.args u).1 = (X86_64.args v).1
    rw [congrArg Prod.fst a.call.args, congrArg Prod.fst b.call.args]
    simp only [Stage.args, sp]
  have arg2 : u.regs.get .rsi = v.regs.get .rsi := by
    change (X86_64.args u).2.1 = (X86_64.args v).2.1
    rw [congrArg (fun p => p.2.1) a.call.args, congrArg (fun p => p.2.1) b.call.args]
    simp only [Stage.args, sp]
  have common : SamePublic u v :=
    ⟨arg1, arg2, a.call.sp.trans (sp ▸ b.call.sp.symm), a.call.link.trans b.call.link.symm⟩
  obtain ⟨pathA, resultA⟩ := reduction_serial a
  obtain ⟨pathB, resultB⟩ := reduction_serial b
  have trace := whole_events_public (clipped a.native) (clipped b.native) common
  exact ⟨_, _, _, pathA, trace.symm ▸ pathB, whole_event_length _ _, resultA, resultB⟩

end Crypto.Ed25519.Verify.X86_64
