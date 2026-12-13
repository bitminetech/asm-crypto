import Proofs.Ed25519Verify.X86AddPair
import Proofs.Ed25519Sub.X86Ambient

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X25519.Add (fieldRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice stackRegion_valid frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.Ed25519.Sub.X86_64 (instructions leftAddr rightAddr resultAddr stackAddr)
open Crypto.Ed25519.Sub.X86_64.Standard (Invocation codeRegion stackRegion)

inductive NegateSlot | x | t

def NegateSlot.stage : NegateSlot → Stage
  | .x => .negateX
  | .t => .negateT

def NegateSlot.source : NegateSlot → Nat
  | .x => 1432
  | .t => 1528

def negateBase (base : Val) := Stage.negateX.address base

theorem negate_link (base : Val) :
    Crypto.Ed25519.PointAdd.X86_64.childBase (addBase base) .sub = negateBase base := by
  change (base + 0xb00#64) + 0xe70#64 = base + 0x1970#64
  bv_omega

theorem negateRegions {slot : NegateSlot} {base : Val} {root s t : Cpu}
    (call : EnteredStage slot.stage base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64) :
    stackRegion t = regionSlice (frame root) 1168 8 ∧
    fieldRegion (leftAddr t) = regionSlice (frame root) 1752 32 ∧
    fieldRegion (rightAddr t) = regionSlice (frame root) slot.source 32 ∧
    fieldRegion (resultAddr t) = regionSlice (frame root) 1176 32 := by
  let sp := root.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1840) :
      regionSlice (frame root) off len = ⟨sp - BitVec.ofNat 64 (1840 - off), len⟩ :=
    stackRegion_slice _ _ _ _ within
  have input : t.regs.get .rdi = s.regs.get .rsp + 576#64 := by
    cases slot <;> exact congrArg Prod.fst call.args
  have out : t.regs.get .rdx = s.regs.get .rsp := by
    cases slot <;> exact congrArg (fun p => p.2.2.1) call.args
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stackRegion, stackAddr, call.sp, outerSP, slice 1168 8 (by decide), BitVec.sub_sub]; rfl
  · rw [leftAddr, input, outerSP, slice 1752 32 (by decide), fieldRegion]
    exact congrArg (fun p => (⟨p, 32⟩ : Region)) (show sp - 664#64 + 576#64 = sp - 88#64 from by bv_omega)
  · cases slot
    · have rhs : t.regs.get .rsi = s.regs.get .rsp + 256#64 := congrArg (fun p => p.2.1) call.args
      rw [rightAddr, rhs, outerSP, show NegateSlot.x.source = 1432 from rfl, slice 1432 32 (by decide), fieldRegion]
      congr 1
      change sp - 664#64 + 256#64 = sp - 408#64
      bv_omega
    · have rhs : t.regs.get .rsi = s.regs.get .rsp + 352#64 := congrArg (fun p => p.2.1) call.args
      rw [rightAddr, rhs, outerSP, show NegateSlot.t.source = 1528 from rfl, slice 1528 32 (by decide), fieldRegion]
      congr 1
      change sp - 664#64 + 352#64 = sp - 312#64
      bv_omega
  · rw [resultAddr, out, outerSP, slice 1176 32 (by decide)]; rfl

structure NegateStage (slot : NegateSlot) (base : Val) (scope : BorrowScope) (root before child : Cpu)
    (physical : Authority) : Prop where
  frameInput : FrameInput scope root physical
  call : EnteredStage slot.stage base before child
  outerSP : before.regs.get .rsp = root.regs.get .rsp - 664#64
  returnCanon : canonical (slot.stage.continuation base) = true
  text : Crypto.Ed25519.Sign.X86_64.Encode.CodeResources scope physical child (negateBase base) instructions
  family : ∀ p, Crypto.Ed25519.PointMul.X86_64.textFootprint (multiplyBase base) p → scope.protected p

set_option maxRecDepth 4000 in
def NegateStage.native {slot base scope root before child physical}
    (r : NegateStage slot base scope root before child physical) : Invocation (negateBase base) := by
  have g := negateRegions r.call r.outerSP
  have frameValid := stackRegion_valid _ _ r.frameInput.space
  have inside (off n : Nat) (fit : off+n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : (frame root).Contains p :=
    regionSlice_inside _ _ _ frameValid fit p h
  have apart (off n : Nat) (fit : 1176+32 ≤ off) (bound : off+n ≤ 1840) :
      (regionSlice (frame root) 1176 32).Disjoint (regionSlice (frame root) off n) :=
    regionSlices_disjoint _ _ _ _ _ frameValid fit bound
  have spEq : child.regs.get .rsp = root.regs.get .rsp - 672#64 := by
    rw [r.call.sp, r.outerSP, BitVec.sub_sub]; rfl
  have stackNat : (child.regs.get .rsp).toNat + 672 = (root.regs.get .rsp).toNat := by
    rw [spEq]
    exact frame_base_end _ _ (by have := r.frameInput.space; omega)
  have align (off n : Nat) (bound : off ≤ 1840) (multiple : off % 8 = 0) :
      (regionSlice (frame root) off n).base.toNat % 8 = 0 := by
    rw [show regionSlice (frame root) off n = _ from stackRegion_slice (root.regs.get .rsp) 1840 off n bound]
    have ar := frame_base_end (root.regs.get .rsp) (1840-off) (by have := r.frameInput.space; omega)
    have := r.frameInput.aligned
    change (root.regs.get .rsp - BitVec.ofNat 64 (1840-off)).toNat % 8 = 0
    omega
  have canonicalFrame (p : Val) (h : (frame root).Contains p) :=
    r.frameInput.canonical p (.inr (r.frameInput.own p h))
  have rd (off n : Nat) (fit : off+n ≤ 1840) (p : Val) (h : (regionSlice (frame root) off n).Contains p) :=
    let mem := inside off n fit p h
    And.intro (canonicalFrame p mem) (r.frameInput.read p mem)
  have rightFit : slot.source + 32 ≤ 1840 := by cases slot <;> decide
  have size : Crypto.Keccak256.byteLength instructions = 78 := by decide +kernel
  have codeShape : Crypto.Ed25519.Sign.X86_64.Encode.imageRegion (negateBase base) instructions =
      codeRegion (negateBase base) := by
    unfold Crypto.Ed25519.Sign.X86_64.Encode.imageRegion codeRegion
    rw [size]
  refine {
    cpu := child
    authority := physical
    pc := r.call.address.trans (by cases slot <;> rfl)
    code := r.text.bytes
    live := r.call.live
    stackAligned := by change (child.regs.get .rsp).toNat % 16 = 8; have := r.frameInput.aligned; omega
    resultAligned := by
      change (fieldRegion (resultAddr child)).base.toNat % 8 = 0
      rw [g.2.2.2]
      exact align 1176 32 (by decide) (by decide)
    leftAligned := by
      change (fieldRegion (leftAddr child)).base.toNat % 8 = 0
      rw [g.2.1]
      exact align 1752 32 (by decide) (by decide)
    rightAligned := by
      change (fieldRegion (rightAddr child)).base.toNat % 8 = 0
      rw [g.2.2.1]
      exact align slot.source 32 (by cases slot <;> decide) (by cases slot <;> decide)
    returnCanonical := r.call.link ▸ r.returnCanon
    codeExtent := codeShape ▸ r.text.valid
    linkExtent := g.1.symm ▸ regionSlice_valid _ _ _ frameValid (by change _ ≤ 1840; decide)
    resultExtent := g.2.2.2.symm ▸ regionSlice_valid _ _ _ frameValid (by change _ ≤ 1840; decide)
    leftExtent := g.2.1.symm ▸ regionSlice_valid _ _ _ frameValid (by change _ ≤ 1840; decide)
    rightExtent := g.2.2.1.symm ▸ regionSlice_valid _ _ _ frameValid rightFit
    separatesLeft := by rw [g.2.2.2, g.2.1]; exact apart _ _ (by decide) (by decide)
    separatesRight := by rw [g.2.2.2, g.2.2.1]; exact apart _ _ (by cases slot <;> decide) rightFit
    separatesCode := fun p ⟨out, code⟩ => r.frameInput.separate p (r.text.owned p (codeShape ▸ code))
      (r.frameInput.own p (inside 1176 32 (by decide) p (g.2.2.2 ▸ out)))
    separatesLink := by
      rw [g.2.2.2, g.1]
      exact fun p ⟨out, link⟩ =>
        regionSlices_disjoint (frame root) 1168 8 1176 32 frameValid (by decide) (by change _ ≤ 1840; decide) p ⟨link, out⟩
    codeAccess := fun p h => ⟨r.frameInput.canonical p (.inl (r.text.owned p (codeShape ▸ h))),
      r.text.exec p (codeShape ▸ h)⟩
    linkAccess := fun p h => rd 1168 8 (by decide) p (g.1 ▸ h)
    leftAccess := fun p h => rd 1752 32 (by decide) p (g.2.1 ▸ h)
    rightAccess := fun p h => rd slot.source 32 rightFit p (g.2.2.1 ▸ h)
    writable := fun p h =>
      let mem := inside 1176 32 (by decide) p (g.2.2.2 ▸ h)
      ⟨canonicalFrame p mem, r.frameInput.write p mem⟩ }

open Crypto.Ed25519.Sub.X86_64.Standard (clipped callScope inputA inputB answer)
open Crypto.Ed25519.Sub.X86_64 (program SameAddress public_trace)
open Crypto.X86_64 (byteView byteView_read platformState)
open Crypto.Ed25519.Sub.X86_64.Standard in
open private nativeEffect from Proofs.Ed25519Sub.X86Ambient in
set_option maxRecDepth 5000 in
theorem negate_native {base : Val} (c : Invocation base) :
    ∃ events, Crypto.X25519.Add.X86_64.Replay instructions base (clipped c).authority c.cpu program events (run c.cpu) ∧
      events.length ≤ 23 ∧
      byteView (run c.cpu).mem = Crypto.Ed25519.Sub.X86_64.storeWords (byteView c.cpu.mem) (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).rip = c.cpu.mem.readSize .q (stackAddr c.cpu) ∧
      (run c.cpu).regs.get .rsp = stackAddr c.cpu + 8#64 ∧ (run c.cpu).ms = none ∧
      (run c.cpu).regs.get .rax = 0 ∧
      (∀ i : Fin 6, (run c.cpu).regs.get (savedReg i) = c.cpu.regs.get (savedReg i)) := by
  let small := clipped c
  have auth : Crypto.Ed25519.Sub.X86_64.Grants base small.authority c.cpu := by
    have size : Crypto.Keccak256.byteLength instructions = 78 := by decide +kernel
    refine ⟨fun i hi => small.codeAccess _ (Crypto.ARM64.Imported.caller_region_contains_offset _ small.codeExtent _ (by simpa [size] using hi)),
      fun i hi => small.leftAccess _ (Crypto.ARM64.Imported.caller_region_contains_offset _ small.leftExtent _ hi),
      fun i hi => small.rightAccess _ (Crypto.ARM64.Imported.caller_region_contains_offset _ small.rightExtent _ hi),
      fun i hi => small.writable _ (Crypto.ARM64.Imported.caller_region_contains_offset _ small.resultExtent _ hi),
      fun i hi => small.linkAccess _ (Crypto.ARM64.Imported.caller_region_contains_offset _ small.linkExtent _ hi)⟩
  obtain ⟨events, replay⟩ := Crypto.Ed25519.Sub.X86_64.path c.pc c.code c.live auth small.executableReadOnly
  obtain ⟨memory, ret, stack, live, zero, regs, _⟩ := nativeEffect c
  exact ⟨events, replay, by rw [replay.event_count]; decide +kernel, memory, ret, stack, live, zero,
    fun i => regs _ (by revert i; decide +kernel) (by revert i; decide +kernel)⟩

theorem NegateStage.scopeRefines {slot base scope root before child physical}
    (r : NegateStage slot base scope root before child physical) :
    (∀ p, (callScope (negateBase base) child).protected p → scope.protected p) ∧
    (∀ p, (callScope (negateBase base) child).exclusive p → scope.exclusive p) := by
  have g := negateRegions r.call r.outerSP
  have own (off n : Nat) (fit : off+n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    r.frameInput.own p (regionSlice_inside _ _ _ (stackRegion_valid _ _ r.frameInput.space) fit p h)
  have size : Crypto.Keccak256.byteLength instructions = 78 := by decide +kernel
  have codeShape : Crypto.Ed25519.Sign.X86_64.Encode.imageRegion (negateBase base) instructions =
      codeRegion (negateBase base) := by
    unfold Crypto.Ed25519.Sign.X86_64.Encode.imageRegion codeRegion
    rw [size]
  have wr (p : Val) (h : (callScope (negateBase base) child).exclusive p) :=
    own 1176 32 (by decide) p (g.2.2.2 ▸ h)
  refine ⟨?_, wr⟩
  intro p h
  rcases h with ((code | link) | ⟨left | right, _⟩) | out
  · exact .inl (r.text.owned p (codeShape ▸ code))
  · exact .inr (own 1168 8 (by decide) p (g.1 ▸ link))
  · exact .inr (own 1752 32 (by decide) p (g.2.1 ▸ left))
  · exact .inr (own slot.source 32 (by cases slot <;> decide) p (g.2.2.1 ▸ right))
  · exact .inr (wr p out)

structure NegateCompleted {slot base scope root before child physical}
    (r : NegateStage slot base scope root before child physical) (out : Cpu) : Prop where
  memory : byteView out.mem = Crypto.Ed25519.Sub.X86_64.storeWords (byteView child.mem) (resultAddr child) (answer child)
  pc : out.rip = slot.stage.continuation base
  stack : out.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = before.regs.get (savedReg i)
  live : out.ms = none
  status : out.regs.get .rax = 0
  frame : ∀ p, ¬(regionSlice (frame root) 1176 32).Contains p → out.mem.read p = child.mem.read p

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem negate_serial {slot base scope root before child physical}
    (r : NegateStage slot base scope root before child physical) :
    ∃ events, Replay scope child events (Crypto.Ed25519.Sub.X86_64.Standard.run child) ∧
      Crypto.X25519.Add.X86_64.Replay instructions (negateBase base) (clipped r.native).authority child program events
        (Crypto.Ed25519.Sub.X86_64.Standard.run child) ∧
      events.length ≤ 23 ∧ NegateCompleted r (Crypto.Ed25519.Sub.X86_64.Standard.run child) := by
  obtain ⟨events, native, length, memory, pc, sp, live, status, saved⟩ := negate_native r.native
  have whereSub : Crypto.Ed25519.PointAdd.X86_64.childBase
      (Crypto.Ed25519.PointMul.X86_64.addBase (multiplyBase base)) .sub = negateBase base :=
    (congrArg (fun a => Crypto.Ed25519.PointAdd.X86_64.childBase a .sub) (add_rebase base)).trans (negate_link base)
  have lifted : Crypto.Ed25519.PointMul.X86_64.NativePath (multiplyBase base)
      (clipped r.native).authority child events (Crypto.Ed25519.Sub.X86_64.Standard.run child) :=
    .ofAdd (.ofSub (by rw [whereSub]; exact native))
  have ctl (p : Val) (h : (codeRegion (negateBase base)).Contains p) :
      (callScope (negateBase base) child).protected p := .inl (.inl (.inl h))
  have restricted : ScopedAuthority scope (clipped r.native).authority :=
    ⟨fun p h => r.scopeRefines.1 p h.2, fun p h => r.scopeRefines.2 p h.2,
      fun p h => r.scopeRefines.1 p (ctl p h.2)⟩
  have hold : ∀ p, Crypto.Ed25519.PointMul.X86_64.textFootprint (multiplyBase base) p → scope.protected p := by
    -- A subtraction replay uses the subtraction image alone. Its fetch is refined below.
    intro p hp
    exact r.family p hp
  have replay := Replay.ofPointMul lifted restricted hold
  have g := negateRegions r.call r.outerSP
  refine ⟨events, replay, native, length,
    ⟨memory, pc.trans r.call.link, ?_, fun i => (saved i).trans (r.call.saved i), live, status, ?_⟩⟩
  · change (Crypto.Ed25519.Sub.X86_64.Standard.run child).regs.get .rsp = stackAddr child + 8#64 at sp
    rw [sp, stackAddr, r.call.sp, BitVec.sub_add_cancel]
  · intro p outside
    exact lifted.keepsNonWritable p (fun h => outside (g.2.2.2 ▸ h.2))

#print axioms negate_serial

set_option maxRecDepth 5000 in
theorem negate_pair {slot base scope root other s t u v left right}
    (a : NegateStage slot base scope root s u left)
    (b : NegateStage slot base scope other t v right)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    let l := Crypto.Ed25519.Sub.X86_64.Standard.run u
    let r := Crypto.Ed25519.Sub.X86_64.Standard.run v
    ∃ events, Replay scope u events l ∧ Replay scope v events r ∧
      events.length ≤ 23 ∧ NegateCompleted a l ∧ NegateCompleted b r := by
  obtain ⟨events, runA, pathA, cost, resultA⟩ := negate_serial a
  obtain ⟨eventsB, runB, pathB, _, resultB⟩ := negate_serial b
  have arg1 : leftAddr u = leftAddr v := by
    change (args u).1 = (args v).1
    rw [congrArg Prod.fst a.call.args, congrArg Prod.fst b.call.args]
    cases slot <;> simp only [NegateSlot.stage, Stage.args, sp]
  have arg2 : rightAddr u = rightAddr v := by
    change (args u).2.1 = (args v).2.1
    rw [congrArg (fun x => x.2.1) a.call.args, congrArg (fun x => x.2.1) b.call.args]
    cases slot <;> simp only [NegateSlot.stage, Stage.args, sp]
  have arg3 : resultAddr u = resultAddr v := by
    change (args u).2.2.1 = (args v).2.2.1
    rw [congrArg (fun x => x.2.2.1) a.call.args, congrArg (fun x => x.2.2.1) b.call.args]
    cases slot <;> simp only [NegateSlot.stage, Stage.args, sp]
  have common : SameAddress u v :=
    ⟨a.call.address.trans b.call.address.symm, arg1, arg2, arg3,
      by unfold stackAddr; rw [a.call.sp, b.call.sp, sp]⟩
  have same := public_trace pathA pathB common
  exact ⟨events, runA, same.symm ▸ runB, cost, resultA, resultB⟩

#print axioms negate_pair

end Crypto.Ed25519.Verify.X86_64
