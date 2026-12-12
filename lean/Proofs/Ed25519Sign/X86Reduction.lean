import Proofs.Ed25519Sign.X86EncodeAdmission
import Proofs.Ed25519Sign.X86ScalarReplay
import Proofs.Ed25519ScalarReduce.X86Ambient

namespace Crypto.Ed25519.Sign.X86_64.Reduction

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64.Encode (CodeResources)
open Crypto.Ed25519.Sign.X86_64.Multiply (slice_members)
open Crypto.Ed25519.ScalarReduce.X86_64
  (Text inputRegion outputRegion scratchRegion linkRegion poolRegion scopeAt
    wholeEvents whole_events_public whole_event_length family afterReturn result_from_schedule SamePublic)
open Crypto.Ed25519.ScalarReduce (modulusWords)
open Crypto.Ed25519.ScalarReduce.X86_64.Standard (Invocation clipped Result)
open Crypto.Ed25519.ScalarMul.X86_64 (Readable)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 450000

inductive Slot | nonce | challenge

def Slot.stage : Slot → Stage
  | .nonce => .nonceReduce
  | .challenge => .challengeReduce

def Slot.digest : Slot → Nat
  | .nonce => 128
  | .challenge => 192

def Slot.dest : Slot → Nat
  | .nonce => 256
  | .challenge => 288

abbrev address (base : Val) := childBase base .nonceReduce

structure Resources (base : Val) (scope : BorrowScope) (physical : Authority) (s : Cpu) : Prop where
  code : ∀ text : Text, CodeResources scope physical s (text.address (address base)) text.bytes
  tableValid : (poolRegion (address base)).Valid
  tableOwned : ∀ p, (poolRegion (address base)).Contains p → scope.shared p
  tableRead : ∀ p, (poolRegion (address base)).Contains p → physical.readable p
  tableWords : ∀ i : Fin 17,
    s.mem.readSize .q ((poolRegion (address base)).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!
  tableAligned : (poolRegion (address base)).base.toNat % 8 = 0

theorem pool_layout (base : Val) : poolRegion (address base) = ⟨modulusBase base, 136⟩ := by
  simp only [poolRegion, childBase, modulusBase, BitVec.add_assoc]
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

theorem dispatch_shape (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let t := childEntry slot.stage s
    t.rip = address base ∧ t.regs.get .rsp = s.regs.get .rsp - 8#64 ∧ t.ms = none ∧
    t.regs.get .rdi = s.regs.get .rsp + BitVec.ofNat 64 slot.digest ∧
    t.regs.get .rsi = s.regs.get .rsp + BitVec.ofNat 64 slot.dest := by
  have location : childBase base slot.stage = address base := by cases slot <;> rfl
  have args := dispatch_child slot.stage base s pc live
  rw [child_dispatch_model slot.stage base s pc live (location.symm ▸ target)]
  simp only [location, setup_live slot.stage s live, Regs.get_set_same, true_and,
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rsi)]
  cases slot <;> exact ⟨congrArg Prod.fst args, congrArg (fun a => a.2.1) args⟩

theorem regions (slot : Slot) (base : Val) (initial s : Cpu)
    (parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) :
    let t := childEntry slot.stage s
    scratchRegion t = regionSlice (frame initial) 928 240 ∧
    linkRegion t = regionSlice (frame initial) 1168 8 ∧
    inputRegion t = regionSlice (frame initial) (1176 + slot.digest) 64 ∧
    outputRegion t = regionSlice (frame initial) (1176 + slot.dest) 32 := by
  obtain ⟨_, sp, _, inp, out⟩ := dispatch_shape slot base s pc live target
  let stack := initial.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1712) :
      regionSlice (frame initial) off len = ⟨stack - BitVec.ofNat 64 (1712 - off), len⟩ :=
    stackRegion_slice stack 1712 off len within
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scratchRegion, sp, parentStack, slice 928 240 (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · rw [linkRegion, sp, parentStack, slice 1168 8 (by decide), BitVec.sub_sub]
    rfl
  · rw [inputRegion, inp, parentStack, slice _ 64 (by cases slot <;> decide)]
    congr 1
    cases slot <;> simp only [Slot.digest] <;> change stack - 536#64 + _ = stack - _ <;> bv_omega
  · rw [outputRegion, out, parentStack, slice _ 32 (by cases slot <;> decide)]
    congr 1
    cases slot <;> simp only [Slot.dest] <;> change stack - 536#64 + _ = stack - _ <;> bv_omega

structure Ready {profile base scope initial} (root : EntryInput profile base scope initial)
    (slot : Slot) (s : Cpu) where
  parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64
  pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.ms = none
  target : canonical (address base) = true
  returnWord : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
    base + BitVec.ofNat 64 (stageSite slot.stage + 5)
  text : Resources base scope root.physical (childEntry slot.stage s)

def Ready.call {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    Invocation (address base) := by
  let t := childEntry slot.stage s
  have shape := dispatch_shape slot base s c.pc c.live c.target
  have geom := regions slot base initial s c.parentStack c.pc c.live c.target
  have scratch := geom.1
  have link := geom.2.1
  have input := geom.2.2.1
  have output := geom.2.2.2
  have fi : 1176 + slot.digest + 64 ≤ 1712 := by cases slot <;> decide
  have fo : 1176 + slot.dest + 32 ≤ 1712 := by cases slot <;> decide
  have rd (off len : Nat) (fit : off + len ≤ 1712) :
      Readable (regionSlice (frame initial) off len) root.physical :=
    ⟨regionSlice_valid _ _ _ root.frameValid fit, fun p h =>
      ⟨root.canonical p (.inr (slice_members root off len fit p h)),
       root.readFrame p (root.framePart off len fit p h)⟩⟩
  have wr (off len : Nat) (fit : off + len ≤ 1712) (p : Val)
      (h : (regionSlice (frame initial) off len).Contains p) :
      canonical p = true ∧ root.physical.writable p :=
    ⟨root.canonical p (.inr (slice_members root off len fit p h)),
     root.writeFrame p (root.framePart off len fit p h)⟩
  have away {r : Region} (owned : ∀ p, r.Contains p → scope.shared p)
      (off len : Nat) (fit : off + len ≤ 1712) :
      (regionSlice (frame initial) off len).Disjoint r :=
    fun p h => root.sharedStable p (owned p h.2) (slice_members root off len fit p h.1)
  have dis (i n j m : Nat) (sep : i+n ≤ j) (fit : j+m ≤ 1712) :
      (regionSlice (frame initial) i n).Disjoint (regionSlice (frame initial) j m) :=
    regionSlices_disjoint _ i n j m root.frameValid sep fit
  have spNat (off : Nat) (fit : off ≤ 1712) (len : Nat) :
      (regionSlice (frame initial) off len).base.toNat + (1712 - off) = (initial.regs.get .rsp).toNat := by
    rw [frame, show (⟨initial.regs.get .rsp - 1712#64, 1712⟩ : Region) =
      Crypto.HMACSHA256.stackRegion (initial.regs.get .rsp) 1712 from rfl, stackRegion_slice _ _ _ _ fit]
    exact frame_base_end _ _ (by have := root.stackSpace; omega)
  refine {
    cpu := t
    authority := root.physical
    entry := shape.1
    live := shape.2.2.1
    code := fun r => (c.text.code r).bytes
    codeValid := fun r => (c.text.code r).valid
    codeAccess := fun r p h => ⟨root.canonical p (.inl ((c.text.code r).owned p h)), (c.text.code r).exec p h⟩
    pool := ⟨c.text.tableValid, fun p h => ⟨root.canonical p (.inl (c.text.tableOwned p h)), c.text.tableRead p h⟩⟩
    poolWords := c.text.tableWords
    input := input.symm ▸ rd _ _ fi
    scratch := scratch.symm ▸ rd 928 240 (by decide)
    link := link.symm ▸ rd 1168 8 (by decide)
    outputValid := output.symm ▸ regionSlice_valid _ _ _ root.frameValid fo
    inputOutput := ?_
    scratchWrite := fun p h => wr 928 240 (by decide) p (scratch ▸ h)
    outputWrite := fun p h => wr _ _ fo p (output ▸ h)
    scratchInput := ?_
    scratchOutput := ?_
    scratchPool := scratch.symm ▸ away c.text.tableOwned 928 240 (by decide)
    scratchLink := ?_
    outputPool := output.symm ▸ away c.text.tableOwned _ _ fo
    outputLink := ?_
    outputCode := fun r => output.symm ▸ away (c.text.code r).owned _ _ fo
    scratchCode := fun r => scratch.symm ▸ away (c.text.code r).owned 928 240 (by decide)
    alignedStack := ?_, inputAligned := ?_, outputAligned := ?_
    poolAligned := c.text.tableAligned
    returnCanonical := ?_ }
  · rw [input, output]; exact dis _ _ _ _ (by cases slot <;> decide) fo
  · rw [scratch, input]; exact dis _ _ _ _ (by cases slot <;> decide) fi
  · rw [scratch, output]; exact dis _ _ _ _ (by cases slot <;> decide) fo
  · rw [scratch, link]; exact dis _ _ _ _ (by decide) (by decide)
  · rw [output, link]
    exact fun p h => dis _ _ _ _ (by cases slot <;> decide) fo p ⟨h.2, h.1⟩
  · have h := spNat 1168 (by decide) 8
    rw [← link] at h
    have a := root.stackAligned
    change (t.regs.get .rsp).toNat + (1712 - 1168) = (initial.regs.get .rsp).toNat at h
    omega
  · rw [input]
    have a := root.stackAligned
    have h := spNat (1176 + slot.digest) (by cases slot <;> decide) 64
    cases slot <;> simp only [Slot.digest] at h ⊢ <;> omega
  · rw [output]
    have a := root.stackAligned
    have h := spNat (1176 + slot.dest) (by cases slot <;> decide) 32
    cases slot <;> simp only [Slot.dest] at h ⊢ <;> omega
  · rw [c.returnWord]
    exact root.canonical _ (root.ownsText _ (by cases slot <;> decide +kernel))

@[simp] theorem Ready.cpu {profile base scope initial root slot s}
    (c : @Ready profile base scope initial root slot s) : c.call.cpu = childEntry slot.stage s := by
  unfold Ready.call
  rfl

attribute [local irreducible] Ready.call

theorem Ready.contains {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    (∀ p, (scopeAt (address base) c.call.cpu).protected p → scope.protected p) ∧
    (∀ p, (scopeAt (address base) c.call.cpu).exclusive p → scope.exclusive p) := by
  obtain ⟨scratch, link, input, output⟩ := regions slot base initial s c.parentStack c.pc c.live c.target
  have fi : 1176 + slot.digest + 64 ≤ 1712 := by cases slot <;> decide
  have fo : 1176 + slot.dest + 32 ≤ 1712 := by cases slot <;> decide
  rw [← c.cpu] at scratch link input output
  have write (p : Val) (h : (scopeAt (address base) c.call.cpu).exclusive p) : scope.exclusive p := by
    rcases h with h | h
    · exact slice_members root 928 240 (by decide) p (scratch ▸ h)
    · exact slice_members root _ _ fo p (output ▸ h)
  refine ⟨?_, write⟩
  intro p h
  rcases h with (⟨r, h⟩ | h | h | ⟨h, _⟩) | h
  · exact .inl ((c.text.code r).owned p h)
  · exact .inl (c.text.tableOwned p h)
  · exact .inr (slice_members root 1168 8 (by decide) p (link ▸ h))
  · exact .inr (slice_members root _ _ fi p (input ▸ h))
  · exact .inr (write p h)

theorem Ready.scoped {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    ScopedAuthority scope (clipped c.call).authority :=
  let inner := (clipped c.call).permissions
  ⟨fun p h => c.contains.1 p (inner.read p h),
   fun p h => c.contains.2 p (inner.write p h),
   fun p h => c.contains.1 p (inner.exec p h)⟩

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

open Crypto.X86_64 (savedReg)
open private lea_based lea_relative mov_effect from Proofs.Ed25519Sign.X86Stages

private theorem setup_saved (slot : Slot) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)) (live : s.ms = none)
    (target : canonical (address base) = true) (i : Fin 6) :
    (childEntry slot.stage s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have loc : childBase base slot.stage = address base := by cases slot <;> rfl
  rw [child_dispatch_model slot.stage base s pc live (loc.symm ▸ target)]
  cases slot <;> fin_cases i <;>
    simp (config := {decide := true}) [Slot.stage, stageSetup, Crypto.ChaCha20.X86_64.execute,
      lea_based, lea_relative, mov_effect, live, savedReg, Regs.get_set_ne]

structure Completed {profile base scope initial} {root : EntryInput profile base scope initial}
    {slot : Slot} {s : Cpu} (c : Ready root slot s) (out : Cpu) : Prop where
  result : Result c.call out
  pc : out.rip = base + BitVec.ofNat 64 (stageSite slot.stage + 5)
  stack : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  frame : ∀ p, ¬(scopeAt (address base) c.call.cpu).exclusive p → out.mem.read p = c.call.cpu.mem.read p

open Crypto.Ed25519.ScalarReduce.X86_64 (code) in
theorem pairedChild {profile base scope initial other}
    {a : EntryInput profile base scope initial} {b : EntryInput profile base scope other}
    {slot s t} (c : Ready a slot s) (d : Ready b slot t) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Replay scope c.call.cpu events u ∧ Replay scope d.call.cpu events v ∧
      events.length = code.length + 3 * ScalarMul.X86_64.code.length + ScalarAdd.X86_64.code.length ∧
      Completed c u ∧ Completed d v := by
  have build {initial p} {root : EntryInput profile base scope initial} (r : Ready root slot p) :
      Replay scope r.call.cpu (wholeEvents (address base) r.call.cpu)
        (afterReturn (address base) r.call.cpu) ∧ Completed r (afterReturn (address base) r.call.cpu) := by
    have shape := dispatch_shape slot base p r.pc r.live r.target
    have result : Crypto.Ed25519.ScalarReduce.X86_64.Result (clipped r.call) _ := serialResult r.call
    have path := (clipped r.call).whole_observed
    have ret : r.call.cpu.mem.readSize .q (r.call.cpu.regs.get .rsp) =
        base + BitVec.ofNat 64 (stageSite slot.stage + 5) := by simpa only [r.cpu] using r.returnWord
    have preserved (i : Fin 6) : r.call.cpu.regs.get (savedReg i) = p.regs.get (savedReg i) := by
      rw [r.cpu]
      exact setup_saved slot base p r.pc r.live r.target i
    refine ⟨Replay.ofLinked path r.scoped (fun text => (r.text.code text).fetch),
      ⟨result, result.pc.trans ret, ?_,
        fun i => (result.nonvolatile i).trans (preserved i), ?_⟩⟩
    · rw [result.stack]
      change r.call.cpu.regs.get .rsp + 8#64 = _
      rw [r.cpu, shape.2.1, BitVec.sub_add_cancel]
    · intro q outside
      exact path.keeps_unwritable q fun write => outside ((clipped r.call).permissions.write q write)
  obtain ⟨cp, cc⟩ := build c
  obtain ⟨dp, dc⟩ := build d
  have l := dispatch_shape slot base s c.pc c.live c.target
  have r := dispatch_shape slot base t d.pc d.live d.target
  have same : SamePublic c.call.cpu d.call.cpu := by
    rw [c.cpu, d.cpu]
    exact ⟨l.2.2.2.1.trans (stack ▸ r.2.2.2.1.symm), l.2.2.2.2.trans (stack ▸ r.2.2.2.2.symm),
      l.2.1.trans (stack ▸ r.2.1.symm), c.returnWord.trans d.returnWord.symm⟩
  have sameTrace := whole_events_public (clipped c.call) (clipped d.call) same
  exact ⟨_, _, _, cp, sameTrace.symm ▸ dp, whole_event_length _ _, cc, dc⟩

#print axioms pairedChild

end Crypto.Ed25519.Sign.X86_64.Reduction
