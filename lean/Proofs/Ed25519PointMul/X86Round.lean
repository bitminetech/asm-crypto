import Proofs.Ed25519PointMul.X86Suffix

namespace Crypto.Ed25519.PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointAdd.X86_64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.X86_64 (Event savedReg)

set_option maxRecDepth 8192

abbrev accumulatorRegion := Child.output .add
abbrev doubledRegion := Child.output .double

def roundScratch (s : Cpu) := slice (stackRegion s) 0 976

private theorem spanOffset (s : Cpu) (off bytes : Nat) :
    slice (stackRegion s) off bytes = slice (roundScratch s) off bytes := by
  unfold roundScratch slice
  simp

private theorem roundOutside {base : Val} (c : Call base) {off bytes : Nat}
    (fit : off + bytes ≤ 976) (positive : 0 < bytes) (p : Val)
    (outside : ¬(roundScratch c.cpu).Contains p) :
    ¬(slice (stackRegion c.cpu) off bytes).Contains p := by
  rw [spanOffset]
  intro h
  have valid : (roundScratch c.cpu).Valid := slice_valid c.stackValid (by change 976 ≤ 1160; decide) (by decide)
  exact outside (slice_inside valid fit positive p h)

private theorem accumulatorValid {base : Val} (c : Call base) : (accumulatorRegion c.cpu).Valid :=
  slice_valid c.stackValid (by change 848 ≤ 1160; decide) (by decide)

private theorem doubledValid {base : Val} (c : Call base) : (doubledRegion c.cpu).Valid :=
  slice_valid c.stackValid (by change 976 ≤ 1160; decide) (by decide)

theorem snapshotValid {base : Val} (c : Call base) : (snapshot c.cpu).Valid :=
  slice_valid c.stackValid (by change 1104 ≤ 1160; decide) (by decide)

theorem roundKeepsSnapshot {base : Val} (c : Call base) {s t : Cpu}
    (frame : ∀ p, ¬(roundScratch c.cpu).Contains p → t.mem.read p = s.mem.read p) :
    pointAt t (snapshot c.cpu).base = pointAt s (snapshot c.cpu).base := by
  apply pointAt_congr (snapshotValid c) rfl
  intro p hp
  exact frame p (fun inside => c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨inside, hp⟩)

theorem scalarAt_congr {s t : Cpu} {region : Region} (valid : region.Valid) (size : region.bytes = 32)
    (mem : ∀ p, region.Contains p → s.mem.read p = t.mem.read p) :
    scalarAt s region.base = scalarAt t region.base := by
  apply Vector.ext
  intro i hi
  simp only [scalarAt, Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (mem _ (caller_region_contains_offset _ valid i (by omega)))

structure RoundInputs {base : Val} (c : Call base) (s : Cpu) (i : Fin 256) : Prop where
  pc : s.rip = base + 363#64
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  live : s.ms = none
  idx : s.regs.get .r12 = BitVec.ofNat 64 i.val
  scalar : s.regs.get .rbp = (scalarRegion c.cpu).base
  dest : s.regs.get .rbx = (outputRegion c.cpu).base

structure RoundResult {base : Val} (c : Call base) (s t : Cpu) (i : Fin 256) : Prop where
  pc : t.rip = if 0 < i.val then base + 363#64 else base + 468#64
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp - 440#64
  live : t.ms = none
  counter : t.regs.get .r12 = (BitVec.ofNat 64 i.val - 1#64) &&& Size.d.mask
  scalar : t.regs.get .rbp = (scalarRegion c.cpu).base
  dest : t.regs.get .rbx = (outputRegion c.cpu).base
  frame : ∀ p, ¬(roundScratch c.cpu).Contains p → t.mem.read p = s.mem.read p

structure RoundTrace {base : Val} (c : Call base) (s t : Cpu) (i : Fin 256) (events : List Event) : Prop where
  phases : ∃ (u d v a : Cpu) (headD eD headA eA pastD pastA : List Event)
      (validD : WellFormed (pointAt u (Child.input .double c.cpu).base))
      (validA : WellFormed (pointAt v (Child.input .add c.cpu).base))
      (validRight : WellFormed (pointAt v (snapshot c.cpu).base))
      (setupD : Dispatch base .double c.borrowed s u headD)
      (setupA : Dispatch base .add c.borrowed d v headA)
      (pathD : NativePath base c.borrowed c.cpu pastD u)
      (pathA : NativePath base c.borrowed c.cpu pastA v)
      (layoutD : ChildLayout c.cpu .double u) (layoutA : ChildLayout c.cpu .add v),
    PointDouble.X86_64.NativePath (doubleBase base) (doubleCall c setupD pathD layoutD validD).borrowed u eD d ∧
    PointAdd.X86_64.NativePath (addBase base) (addCall c setupA pathA layoutA validA validRight).borrowed v eA a ∧
    u.mem.readSize .q (u.regs.get .rsp) = d.rip ∧
    v.mem.readSize .q (v.regs.get .rsp) = a.rip ∧
    a.regs.get .rsp = c.cpu.regs.get .rsp - 440#64 ∧
    a.regs.get .rbp = (scalarRegion c.cpu).base ∧
    a.regs.get .r12 = BitVec.ofNat 64 i.val ∧
    events = headD ++ (eD ++ (headA ++ (eA ++ suffixEvents base (scalarAddress a) (a.regs.get .rsp))))
  exit : RoundResult c s t i

set_option maxHeartbeats 5500000 in
theorem roundReplay {base : Val} (c : Call base) {s : Cpu} {past : List Event}
    (prefixRun : NativePath base c.borrowed c.cpu past s) (i : Fin 256)
    (input : RoundInputs c s i) (valid : WellFormed (pointAt s (accumulatorRegion c.cpu).base))
    (right : WellFormed (pointAt s (snapshot c.cpu).base)) :
    ∃ t events, NativePath base c.borrowed s events t ∧ events.length ≤ 3432 ∧
      RoundTrace c s t i events ∧
      ∃ doubled added,
        (Crypto.Ed25519.PointEncode.fields doubled).point =
          Crypto.Ed25519.PublicKey.double (Crypto.Ed25519.PointEncode.fields (pointAt s (accumulatorRegion c.cpu).base)).point ∧
        (Crypto.Ed25519.PointEncode.fields added).point =
          Crypto.Ed25519.PublicKey.add (Crypto.Ed25519.PointEncode.fields doubled).point
            (Crypto.Ed25519.PointEncode.fields (pointAt s (snapshot c.cpu).base)).point ∧
        pointAt t (accumulatorRegion c.cpu).base =
          if ScalarBit (scalarAt s (scalarRegion c.cpu).base) i.val then added else doubled := by
  obtain ⟨u, hd, setupD⟩ := dispatch c .double s (c.keepsText prefixRun c.text) input.pc input.live input.sp
  let pathD := prefixRun.append setupD.path
  let layoutD := setupD.layout input.sp
  have uIn : pointAt u (accumulatorRegion c.cpu).base = pointAt s (accumulatorRegion c.cpu).base := by
    apply pointAt_congr (accumulatorValid c) rfl
    intro p hp
    exact setupD.keeps input.sp p (fun hit =>
      c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
  let validD := uIn.symm ▸ valid
  obtain ⟨d, ed, retD, countD, resultD, childD⟩ := doubleReplay c setupD pathD layoutD validD
  let ranD := pathD.append retD
  obtain ⟨v, ha, setupA⟩ := dispatch c .add d (c.keepsText ranD c.text) resultD.pc resultD.live resultD.stack
  let pathA := ranD.append setupA.path
  let layoutA := setupA.layout resultD.stack
  have vIn : pointAt v (doubledRegion c.cpu).base = pointAt d (doubledRegion c.cpu).base := by
    apply pointAt_congr (doubledValid c) rfl
    intro p hp
    exact setupA.keeps resultD.stack p (fun hit =>
      c.sliceApart (by decide) (by decide) (by decide) (by decide) (by decide) p ⟨hit, hp⟩)
  have rightKept : pointAt v (snapshot c.cpu).base = pointAt s (snapshot c.cpu).base := by
    apply roundKeepsSnapshot c
    intro p outside
    have link := roundOutside c (off := 712) (bytes := 8) (by decide) (by decide) p outside
    have scratch := roundOutside c (off := 192) (bytes := 520) (by decide) (by decide) p outside
    have output := roundOutside c (off := 848) (bytes := 128) (by decide) (by decide) p outside
    exact (setupA.keeps resultD.stack p link).trans ((resultD.frame p scratch output).trans (setupD.keeps input.sp p link))
  let validA := vIn.symm ▸ resultD.valid
  let validRight := rightKept.symm ▸ right
  obtain ⟨a, ea, retA, countA, resultA, childA⟩ := addReplay c setupA pathA layoutA validA validRight
  have saved (j : Fin 6) : a.regs.get (savedReg j) = s.regs.get (savedReg j) :=
    (resultA.saved j).trans ((setupA.saved j).trans ((resultD.saved j).trans (setupD.saved j)))
  have aScalar : a.regs.get .rbp = (scalarRegion c.cpu).base := (saved ⟨1, by decide⟩).trans input.scalar
  have aIndex : a.regs.get .r12 = BitVec.ofNat 64 i.val := (saved ⟨2, by decide⟩).trans input.idx
  have aDest : a.regs.get .rbx = (outputRegion c.cpu).base := (saved ⟨0, by decide⟩).trans input.dest
  have aFrame (p : Val) (outside : ¬(roundScratch c.cpu).Contains p) : a.mem.read p = s.mem.read p := by
    have link := roundOutside c (off := 712) (bytes := 8) (by decide) (by decide) p outside
    have ds := roundOutside c (off := 192) (bytes := 520) (by decide) (by decide) p outside
    have dr := roundOutside c (off := 848) (bytes := 128) (by decide) (by decide) p outside
    have ass := roundOutside c (off := 0) (bytes := 712) (by decide) (by decide) p outside
    have ar := roundOutside c (off := 720) (bytes := 128) (by decide) (by decide) p outside
    exact (resultA.frame p ass ar).trans ((setupA.keeps resultD.stack p link).trans
      ((resultD.frame p ds dr).trans (setupD.keeps input.sp p link)))
  have scalarBytes : scalarAt a (scalarRegion c.cpu).base = scalarAt s (scalarRegion c.cpu).base := by
    apply scalarAt_congr c.scalarFits rfl
    intro p hp
    exact aFrame p (fun h => c.stackShared p
      (slice_inside c.stackValid (by change 976 ≤ 1160; decide) (by decide) p h)
        (.inr (.inr (.inr (.inl hp)))))
  have keptDouble : pointAt a (doubledRegion c.cpu).base = pointAt d (doubledRegion c.cpu).base := by
    apply pointAt_congr (doubledValid c) rfl
    intro p hp
    have outside {off bytes : Nat} (fit : off+bytes ≤ 1160) (positive : 0 < bytes) (away : off+bytes ≤ 848) :
        ¬(slice (stackRegion c.cpu) off bytes).Contains p := fun h =>
      c.sliceApart fit (by decide) positive (by decide) (.inl away) p ⟨h, hp⟩
    exact (resultA.frame p (outside (by decide) (by decide) (by decide))
      (outside (by decide) (by decide) (by decide))).trans
      (setupA.keeps resultD.stack p (outside (by decide) (by decide) (by decide)))
  obtain ⟨t, suffix, step⟩ := suffixReplay c a i (c.keepsText (pathA.append retA) c.text)
    resultA.pc resultA.live resultA.stack aScalar aIndex
  have final : RoundResult c s t i :=
    ⟨step.pc, step.stack, step.live, step.counter, step.scalar.trans aScalar, step.destination.trans aDest,
      fun p hp => (step.frame p (roundOutside c (off := 720) (bytes := 128) (by decide) (by decide) p hp)).trans (aFrame p hp)⟩
  refine ⟨t, _, setupD.path.append (retD.append (setupA.path.append (retA.append suffix))), ?_,
    ⟨⟨u, d, v, a, hd, ed, ha, ea, past ++ hd, ((past ++ hd) ++ ed) ++ ha, validD, validA, validRight, setupD, setupA, pathD, pathA, layoutD, layoutA,
      childD, childA, setupD.returnWord.trans resultD.pc.symm, setupA.returnWord.trans resultA.pc.symm,
      resultA.stack, aScalar, aIndex, rfl⟩, final⟩, pointAt d (doubledRegion c.cpu).base,
    pointAt a (accumulatorRegion c.cpu).base, ?_, ?_, ?_⟩
  · simp only [List.length_append, setupD.count, setupA.count, suffixEvents_count]
    have cd : ed.length ≤ 1498 := countD
    have ca : ea.length ≤ 1772 := countA
    change 2 + 1 + (ed.length + (3 + 1 + (ea.length + 155))) ≤ 3432
    omega
  · rw [← uIn]
    exact resultD.coordinates
  · rw [← vIn, ← rightKept]
    exact resultA.coordinates
  · rw [step.acc, scalarSelected_eq a i aIndex, aScalar, scalarBytes, keptDouble]

#print axioms roundReplay

end Crypto.Ed25519.PointMul.X86_64
