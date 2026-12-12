import Proofs.Ed25519Sign.X86ProductGeometry

namespace Crypto.Ed25519.Sign.X86_64.Product

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64.Multiply (slice_members)
open Crypto.Ed25519.ScalarMul.X86_64
  (Readable leftRegion rightRegion resultRegion tableRegion codeRegion scratchRegion stackRegion linkRegion
    callScope reordered public_trace)
open Crypto.Ed25519.ScalarMul.X86_64.Standard (Invocation clipped Result serialResult)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs PublicPointers)
open Crypto.Ed25519.ScalarReduce.X86_64 (poolRegion)

set_option maxRecDepth 12000
set_option maxHeartbeats 300000

structure Ready {profile base scope initial} (root : EntryInput profile base scope initial)
    (slot : Slot) (s : Cpu) where
  parentStack : s.regs.get .rsp = initial.regs.get .rsp - 536#64
  modulusPtr : s.regs.get .r12 = modulusBase base
  pc : s.rip = base + BitVec.ofNat 64 (stageStart slot.stage)
  live : s.ms = none
  target : canonical (address base) = true
  returnWord : (childEntry slot.stage s).mem.readSize .q ((childEntry slot.stage s).regs.get .rsp) =
    base + BitVec.ofNat 64 (stageSite slot.stage + 5)
  text : Reduction.Resources base scope root.physical (childEntry slot.stage s)
  modulus : Modulus (readLimbs (childEntry slot.stage s).mem (modulusBase base)).value
    ((childEntry slot.stage s).mem.readSize .q (modulusBase base + 32#64)).toNat
  rightBound : (readLimbs (childEntry slot.stage s).mem (rightArea slot base initial).base).value <
    (readLimbs (childEntry slot.stage s).mem (modulusBase base)).value

def Ready.call {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    Invocation (address base) := by
  let t := childEntry slot.stage s
  have shape := dispatch_shape slot base s c.pc c.live c.target
  have geom := regions slot base initial s c.parentStack c.modulusPtr c.pc c.live c.target
  have scratch := geom.1
  have stack := geom.2.1
  have link := geom.2.2.1
  have left := geom.2.2.2.1
  have right := geom.2.2.2.2.1
  have table := geom.2.2.2.2.2.1
  have output := geom.2.2.2.2.2.2
  have lf : 1176 + slot.left + 32 ≤ 1712 := by cases slot <;> decide
  have ofit : 1176 + slot.dest + 32 ≤ 1712 := by cases slot <;> decide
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
  have shared (off len : Nat) (fit : off + len ≤ 136) (p : Val)
      (h : (regionSlice (poolRegion (Reduction.address base)) off len).Contains p) :
      (poolRegion (Reduction.address base)).Contains p :=
    regionSlice_inside _ _ _ c.text.tableValid fit p h
  have away {r : Region} (owned : ∀ p, r.Contains p → scope.shared p)
      (off len : Nat) (fit : off + len ≤ 1712) :
      (regionSlice (frame initial) off len).Disjoint r :=
    fun p h => root.sharedStable p (owned p h.2) (slice_members root off len fit p h.1)
  have dis (i n j m : Nat) (sep : i+n ≤ j) (fit : j+m ≤ 1712) :
      (regionSlice (frame initial) i n).Disjoint (regionSlice (frame initial) j m) :=
    regionSlices_disjoint _ i n j m root.frameValid sep fit
  have stackNat (off : Nat) (fit : off ≤ 1712) (len : Nat) :
      (regionSlice (frame initial) off len).base.toNat + (1712 - off) = (initial.regs.get .rsp).toNat := by
    change (regionSlice (Crypto.HMACSHA256.stackRegion (initial.regs.get .rsp) 1712) off len).base.toNat + _ = _
    rw [stackRegion_slice _ _ _ _ fit]
    exact frame_base_end _ _ (by have := root.stackSpace; omega)
  have code := (c.text.code .multiply)
  rw [code_place base] at code
  refine {
    cpu := t
    authority := root.physical
    pc := shape.1
    live := shape.2.2.1
    code := code.bytes
    stackAligned := ?_
    leftAligned := ?_
    rightAligned := ?_
    resultAligned := ?_
    tableAligned := ?_
    codeExtent := code.valid
    codeAccess := fun p h => ⟨root.canonical p (.inl (code.owned p h)), code.exec p h⟩
    left := left.symm ▸ rd _ _ lf
    right := ?_
    table := table.symm ▸ ⟨c.text.tableValid, fun p h =>
        ⟨root.canonical p (.inl (c.text.tableOwned p h)), c.text.tableRead p h⟩⟩
    stackExtent := stack.symm ▸ regionSlice_valid _ _ _ root.frameValid (by change 1176 ≤ 1712; decide)
    stackResult := ?_
    scratch := scratch.symm ▸ rd 1120 48 (by decide)
    scratchWrite := fun p h => wr 1120 48 (by decide) p (scratch ▸ h)
    scratchLeft := ?_
    scratchRight := ?_
    scratchTable := scratch.symm ▸ table.symm ▸ away c.text.tableOwned _ _ (by decide)
    link := link.symm ▸ rd 1168 8 (by decide)
    resultLeft := ?_
    resultRight := ?_
    resultTable := output.symm ▸ table.symm ▸ away c.text.tableOwned _ _ ofit
    resultCode := output.symm ▸ away code.owned _ _ ofit
    scratchCode := scratch.symm ▸ away code.owned _ _ (by decide)
    resultExtent := output.symm ▸ regionSlice_valid _ _ _ root.frameValid ofit
    resultWrite := fun p h => wr _ _ ofit p (output ▸ h)
    returnCanonical := ?_
    modulus := ?_
    rightBound := ?_ }
  · have h := stackNat 1168 (by decide) 8
    rw [← link] at h
    have a := root.stackAligned
    change (t.regs.get .rsp).toNat + (1712 - 1168) = (initial.regs.get .rsp).toNat at h
    omega
  · rw [left]
    have h := stackNat (1176 + slot.left) (by cases slot <;> decide) 32
    have a := root.stackAligned
    cases slot <;> simp only [Slot.left] at h ⊢ <;> omega
  · rw [right]
    cases slot
    · change (regionSlice (frame initial) 1464 32).base.toNat % 8 = 0
      have h := stackNat 1464 (by decide) 32
      have a := root.stackAligned
      omega
    · exact Crypto.Poly1305.RISCV64.aligned_add _ _ c.text.tableAligned (by decide)
  · rw [output]
    have h := stackNat (1176 + slot.dest) (by cases slot <;> decide) 32
    have a := root.stackAligned
    cases slot <;> simp only [Slot.dest] at h ⊢ <;> omega
  · rw [table]; exact c.text.tableAligned
  · rw [right]
    cases slot
    · exact rd 1464 32 (by decide)
    · refine ⟨regionSlice_valid _ _ _ c.text.tableValid (by change 104 ≤ 136; decide), fun p h => ?_⟩
      have hp := shared 72 32 (by decide) p h
      exact ⟨root.canonical p (.inl (c.text.tableOwned p hp)), c.text.tableRead p hp⟩
  · rw [stack, output]; exact dis _ _ _ _ (by cases slot <;> decide) ofit
  · rw [scratch, left]; exact dis _ _ _ _ (by cases slot <;> decide) lf
  · rw [scratch, right]
    cases slot
    · exact dis _ _ 1464 32 (by decide) (by decide)
    · exact away (fun p h => c.text.tableOwned p (shared 72 32 (by decide) p h)) _ _ (by decide)
  · rw [output, left]
    cases slot
    · exact fun p h => dis 1176 32 1496 32 (by decide) (by decide) p ⟨h.2, h.1⟩
    · exact dis 1304 32 1496 32 (by decide) (by decide)
  · rw [output, right]
    cases slot
    · exact fun p h => dis 1464 32 1496 32 (by decide) (by decide) p ⟨h.2, h.1⟩
    · exact away (fun p h => c.text.tableOwned p (shared 72 32 (by decide) p h)) _ _ (by decide)
  · rw [c.returnWord]
    exact root.canonical _ (root.ownsText _ (by cases slot <;> decide +kernel))
  · rw [table, Reduction.pool_layout]; exact c.modulus
  · rw [right, table, Reduction.pool_layout]; exact c.rightBound

@[simp] theorem Ready.cpu {profile base scope initial root slot s}
    (c : @Ready profile base scope initial root slot s) : c.call.cpu = childEntry slot.stage s := by
  unfold Ready.call
  rfl

attribute [local irreducible] Ready.call

theorem Ready.scoped {profile base scope initial root slot s} (c : @Ready profile base scope initial root slot s) :
    ScopedAuthority scope (clipped c.call).authority := by
  have geom := regions slot base initial s c.parentStack c.modulusPtr c.pc c.live c.target
  have ⟨scratch, _, link, left, right, table, output⟩ := geom
  rw [← c.cpu] at scratch link left right table output
  have lf : 1176 + slot.left + 32 ≤ 1712 := by cases slot <;> decide
  have ofit : 1176 + slot.dest + 32 ≤ 1712 := by cases slot <;> decide
  have write (p : Val) (h : (callScope (address base) c.call.cpu).exclusive p) : scope.exclusive p := by
    rcases h with h | h
    · exact slice_members root _ _ ofit p (output ▸ h)
    · exact slice_members root 1120 48 (by decide) p (scratch ▸ h)
  have read (p : Val) (h : (callScope (address base) c.call.cpu).protected p) : scope.protected p := by
    rcases h with (h | h | h | h | h) | h
    · have code := (c.text.code .multiply)
      rw [code_place base] at code
      exact .inl (code.owned p h)
    · exact .inr (slice_members root 1168 8 (by decide) p (link ▸ h))
    · exact .inr (slice_members root _ _ lf p (left ▸ h))
    · have r := right ▸ h
      cases slot
      · exact .inr (slice_members root 1464 32 (by decide) p r)
      · exact .inl (c.text.tableOwned p (regionSlice_inside _ 72 32 c.text.tableValid (by change 104 ≤ 136; decide) p r))
    · exact .inl (c.text.tableOwned p (table ▸ h))
    · exact .inr (write p h)
  have inner := (clipped c.call).permissions
  exact ⟨fun p h => read p (inner.read p h), fun p h => write p (inner.write p h),
    fun p h => read p (inner.exec p h)⟩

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
  frame : ∀ p, ¬(callScope (address base) c.call.cpu).exclusive p → out.mem.read p = c.call.cpu.mem.read p

open Crypto.Ed25519.ScalarMul.X86_64 (code)
open Crypto.ChaCha20.X86_64 (execute)

attribute [local irreducible] code

theorem pairedChild {profile base scope initial other}
    {a : EntryInput profile base scope initial} {b : EntryInput profile base scope other}
    {slot s t} (c : Ready a slot s) (d : Ready b slot t) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Replay scope c.call.cpu events u ∧ Replay scope d.call.cpu events v ∧
      events.length = code.length ∧ Completed c u ∧ Completed d v := by
  have build {initial p} {root : EntryInput profile base scope initial} (r : Ready root slot p) :
      ∃ events, Crypto.X86_64.LocalReplay.Replay ScalarMulImage.X86_64.instructions (address base)
        (clipped r.call).authority r.call.cpu code events (execute code r.call.cpu) ∧
      Replay scope r.call.cpu events (execute code r.call.cpu) ∧ Completed r (execute code r.call.cpu) := by
    obtain ⟨events, path, resolved⟩ := serialResult r.call
    have result : Crypto.Ed25519.ScalarMul.X86_64.Result (clipped r.call) (execute code r.call.cpu) := resolved
    have code := (r.text.code .multiply)
    rw [code_place base] at code
    have shape := dispatch_shape slot base p r.pc r.live r.target
    have ret : r.call.cpu.mem.readSize .q (r.call.cpu.regs.get .rsp) =
        base + BitVec.ofNat 64 (stageSite slot.stage + 5) := by simpa only [r.cpu] using r.returnWord
    have preserved (i : Fin 6) : r.call.cpu.regs.get (savedReg i) = p.regs.get (savedReg i) := by
      rw [r.cpu]
      exact setup_saved slot base p r.pc r.live r.target i
    refine ⟨events, path, Replay.ofScalar path r.scoped code.fetch,
      ⟨result, result.pc.trans ret, ?_, fun i => (result.callee i).trans (preserved i), ?_⟩⟩
    · rw [result.stack]
      change r.call.cpu.regs.get .rsp + 8#64 = _
      rw [r.cpu, shape.2.1, BitVec.sub_add_cancel]
    · intro q outside
      exact (Replay.ofScalar path (clipped r.call).permissions (clipped r.call).codeProtected).frame q outside
  obtain ⟨events, rawC, cp, cc⟩ := build c
  obtain ⟨eventsD, rawD, dp, dc⟩ := build d
  have l := dispatch_shape slot base s c.pc c.live c.target
  have r := dispatch_shape slot base t d.pc d.live d.target
  have table : s.regs.get .r12 = t.regs.get .r12 := c.modulusPtr.trans d.modulusPtr.symm
  have same : PublicPointers (reordered c.call.cpu) (reordered d.call.cpu) := by
    rw [c.cpu, d.cpu]
    refine ⟨l.2.1.trans (stack ▸ r.2.1.symm),
      l.2.2.2.2.2.2.trans (stack ▸ r.2.2.2.2.2.2.symm),
      l.2.2.2.1.trans (stack ▸ r.2.2.2.1.symm), ?_,
      l.2.2.2.2.2.1.trans (table ▸ r.2.2.2.2.2.1.symm)⟩
    change (childEntry slot.stage s).regs.get .rsi = (childEntry slot.stage t).regs.get .rsi
    rw [l.2.2.2.2.1, r.2.2.2.2.1]
    cases slot
    · simp only [Slot.right, stack]
    · simp only [Slot.right, table]
  have trace : events = eventsD :=
    rawC.observes.trans ((public_trace (clipped c.call) (clipped d.call) same).trans rawD.observes.symm)
  exact ⟨_, _, _, cp, trace.symm ▸ dp, rawC.event_count, cc, dc⟩

#print axioms pairedChild

end Crypto.Ed25519.Sign.X86_64.Product
