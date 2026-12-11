import Proofs.BlsG1InSubgroup.X86SavedStack

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_write64 savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (write64_cells_outside caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice_valid slices_disjoint)
open Crypto.BlsG1Double (readPoint pointValue coordinates decode pointRegion onCurve)
open EthLib.Cryptography.Bls (Fp G1 blsX)

set_option maxRecDepth 16000

def initialPoint {adx : Bool} {base : Val} (c : Invocation adx base) : G1 Fp :=
  decode (readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi))

theorem first_scalar_input {adx : Bool} {base : Val} (c : Invocation adx base)
    {s : Cpu} {events : List Event} (prefixRun : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events s)
    (stage : AtScalar c false s) :
    let child := scalarEntry adx false s
    Crypto.BlsG1Neg.Valid (readPoint (byteView child.mem) (child.regs.get .rdi)) ∧
      decode (readPoint (byteView child.mem) (child.regs.get .rdi)) = initialPoint c := by
  obtain ⟨setup,entered⟩ := scalar_setup c stage (c.image_after prefixRun .wrapper)
  have mem := c.input_after (prefixRun.append setup)
  change Crypto.BlsG1Neg.Valid (readPoint (byteView (scalarEntry adx false s).mem) ((scalarEntry adx false s).regs.get .rdi)) ∧ _
  rw [entered.point]
  simp only [Bool.false_eq_true,if_false,stage.point,mem,initialPoint]
  exact ⟨c.canonicalPoint,trivial⟩

theorem after_first {adx : Bool} {base : Val} {c : Invocation adx base}
    {s t : Cpu} {p : G1 Fp} (before : AtScalar c false s) (done : ScalarRetirement base false s t p) :
    AtScalar c true t := by
  refine ⟨?_,done.live,done.stack.trans before.stack,?_⟩
  · rw [done.pc]
    change base + 96#64 + 5#64 = base + 101#64
    bv_omega
  · exact (done.saved 0).trans before.point

theorem second_scalar_input {adx : Bool} {base : Val} {c : Invocation adx base} {first s : Cpu}
    {p : G1 Fp} (before : AtScalar c false first) (done : ScalarRetirement base false first s p) :
    let child := scalarEntry adx true s
    Crypto.BlsG1Neg.Valid (readPoint (byteView child.mem) (child.regs.get .rdi)) ∧
      decode (readPoint (byteView child.mem) (child.regs.get .rdi)) = Crypto.BlsG1Mul.reference blsX p := by
  let stage := after_first before done
  let child := scalarEntry adx true s
  have entered := scalar_entry adx true base s stage.live stage.pc c.scalar_pc
  have source := scalar_register_input stage.stack entered stage.point
  change pointRegion (child.regs.get .rdi) = scalarFirst c.cpu at source
  have valid : (pointRegion (child.regs.get .rdi)).Valid := by
    rw [source]
    exact slice_valid _ _ _ c.stackValid (by change 2032+144 ≤ 2288; decide) (by decide)
  have link : (nestedLink c.cpu).Valid :=
    slice_valid _ _ _ c.stackValid (by change 1880+8 ≤ 2288; decide) (by decide)
  have apart : (nestedLink c.cpu).Disjoint (scalarFirst c.cpu) :=
    slices_disjoint _ _ _ _ _ c.stackValid (by decide : 1880+8 ≤ 2032) (by decide : 2032+144 ≤ 2288)
      (by decide) (by decide)
  have mem : readPoint (byteView child.mem) (child.regs.get .rdi) =
      readPoint (byteView s.mem) (child.regs.get .rdi) := by
    apply read_point_frame valid
    intro a inside
    rw [source] at inside
    change (byteView (scalarEntry adx true s).mem).cells a = _
    rw [entered.memory,byteView_write64,nested_link_base stage.stack]
    exact write64_cells_outside _ _ _ _ (caller_outside_delta _ link a (fun h => apart _ ⟨h,inside⟩))
  have val := done.value
  change pointValue (byteView s.mem) (first.regs.get .rsp + 144#64) = _ at val
  have addr : child.regs.get .rdi = first.regs.get .rsp + 144#64 := by
    change (scalarEntry adx true s).regs.get .rdi = _
    simpa only [if_true,done.stack] using entered.point
  change Crypto.BlsG1Neg.Valid (readPoint (byteView child.mem) (child.regs.get .rdi)) ∧ _
  rw [mem,addr]
  exact point_value_to_coordinates val

structure ScalarPrefixResult {adx : Bool} {base : Val} (c : Invocation adx base) (s : Cpu) : Prop where
  pc : s.rip = base + 124#64
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64
  point : s.regs.get .rbx = c.cpu.regs.get .rdi
  destination : s.regs.get .rbp = c.cpu.regs.get .rsi
  inputInf : s.getReg .b .r12 = (frontState c.cpu).getReg .b .r12
  savedArea : SavedRegisters c.cpu s
  result : pointValue (byteView s.mem) (s.regs.get .rsp) =
    coordinates (Crypto.BlsG1Mul.reference blsX (Crypto.BlsG1Mul.reference blsX (initialPoint c)))

theorem scalar_prefix_result {adx : Bool} {base : Val} {c : Invocation adx base} {s t : Cpu}
    (front : FrontResult c)
    (first : ScalarRetirement base false (frontState c.cpu) s (initialPoint c))
    (second : ScalarRetirement base true s t (Crypto.BlsG1Mul.reference blsX (initialPoint c)))
    (saved : SavedRegisters c.cpu t) :
    ScalarPrefixResult c t := by
  have save (i : Fin 6) := (second.saved i).trans (first.saved i)
  refine ⟨?_,second.live,second.stack.trans (first.stack.trans front.stage.stack),
    (save 0).trans front.stage.point,(save 1).trans front.destination,?_,saved,?_⟩
  · rw [second.pc]
    change base + 119#64 + 5#64 = base + 124#64
    bv_omega
  · change Value.trunc .b (t.regs.get .r12) = Value.trunc .b ((frontState c.cpu).regs.get .r12)
    exact congrArg (Value.trunc .b) (save 2)
  · rw [second.stack]
    exact second.value

def scalarPrefixCount (adx : Bool) : Nat :=
  captureCode.length + (Probe.inputZ.code.length + inputMarkers.length) +
    ((4 + scalarCount adx) + (4 + scalarCount adx))

@[simp] theorem front_events_length (s : Cpu) :
    (frontEvents s).length = captureCode.length + (Probe.inputZ.code.length + inputMarkers.length) := by
  simp [frontEvents]

namespace StandardScalar

theorem scalar_prefix_pair {base : Val} (a b : Invocation false base)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (point : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (extent : (scalarLiteralRegion base).Valid)
    (ia : ImageFacts base a.cpu) (ib : ImageFacts base b.cpu)
    (fa : ScalarLiteralLoaded base a.cpu) (fb : ScalarLiteralLoaded base b.cpu) :
    ∃ x y shared, LinkedReplay (linkedFamily false base) a.clipped a.cpu shared x ∧
      LinkedReplay (linkedFamily false base) b.clipped b.cpu shared y ∧
      ScalarPrefixResult a x ∧ ScalarPrefixResult b y ∧ shared.length = scalarPrefixCount false := by
  obtain ⟨frontA,atA⟩ := front_replay a
  obtain ⟨frontB,atB⟩ := front_replay b
  obtain ⟨canA,pa⟩ := first_scalar_input a frontA atA.stage
  obtain ⟨canB,pb⟩ := first_scalar_input b frontB atB.stage
  have pairedFront := front_public (a.entry.trans b.entry.symm) stack point a.live b.live
  obtain ⟨x,y,one,pathA,pathB,resultA,resultB,frameA,frameB,count1⟩ :=
    retire_wrapper_pair a b frontA frontB atA.stage atB.stage
      (by rw [atA.stage.stack,atB.stage.stack,stack]) (by rw [atA.stage.point,atB.stage.point,point])
      extent ia ib fa fb _ _ canA canB pa pb a.curve b.curve
  have stageA := after_first atA.stage resultA
  have stageB := after_first atB.stage resultB
  obtain ⟨ca,da⟩ := second_scalar_input atA.stage resultA
  obtain ⟨cb,db⟩ := second_scalar_input atB.stage resultB
  obtain ⟨x',y',two,secondA,secondB,doneA,doneB,frameC,frameD,count2⟩ :=
    retire_wrapper_pair a b (frontA.append pathA) (frontB.append pathB) stageA stageB
      (by rw [stageA.stack,stageB.stack,stack]) (by rw [stageA.point,stageB.point,point])
      extent ia ib fa fb _ _ ca cb da db
      (Crypto.BlsG1Mul.reference_on_curve blsX _ a.curve) (Crypto.BlsG1Mul.reference_on_curve blsX _ b.curve)
  exact ⟨x',y',_,frontA.append (pathA.append secondA),pairedFront.symm ▸ frontB.append (pathB.append secondB),
    scalar_prefix_result atA resultA doneA
      (scalar_preserves_saves stageA frameC (scalar_preserves_saves atA.stage frameA (front_saves a))),
    scalar_prefix_result atB resultB doneB
      (scalar_preserves_saves stageB frameD (scalar_preserves_saves atB.stage frameB (front_saves b))),by simp [scalarPrefixCount,count1,count2]⟩

#print axioms scalar_prefix_pair

end StandardScalar

namespace ADXScalar

theorem scalar_prefix_pair {base : Val} (a b : Invocation true base)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (point : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (extent : (scalarLiteralRegion base).Valid)
    (ia : ImageFacts base a.cpu) (ib : ImageFacts base b.cpu)
    (fa : ScalarLiteralLoaded base a.cpu) (fb : ScalarLiteralLoaded base b.cpu) :
    ∃ x y shared, LinkedReplay (linkedFamily true base) a.clipped a.cpu shared x ∧
      LinkedReplay (linkedFamily true base) b.clipped b.cpu shared y ∧
      ScalarPrefixResult a x ∧ ScalarPrefixResult b y ∧ shared.length = scalarPrefixCount true := by
  obtain ⟨frontA,atA⟩ := front_replay a
  obtain ⟨frontB,atB⟩ := front_replay b
  obtain ⟨canA,pa⟩ := first_scalar_input a frontA atA.stage
  obtain ⟨canB,pb⟩ := first_scalar_input b frontB atB.stage
  have pairedFront := front_public (a.entry.trans b.entry.symm) stack point a.live b.live
  obtain ⟨x,y,one,pathA,pathB,resultA,resultB,frameA,frameB,count1⟩ :=
    retire_wrapper_pair a b frontA frontB atA.stage atB.stage
      (by rw [atA.stage.stack,atB.stage.stack,stack]) (by rw [atA.stage.point,atB.stage.point,point])
      extent ia ib fa fb _ _ canA canB pa pb a.curve b.curve
  have stageA := after_first atA.stage resultA
  have stageB := after_first atB.stage resultB
  obtain ⟨ca,da⟩ := second_scalar_input atA.stage resultA
  obtain ⟨cb,db⟩ := second_scalar_input atB.stage resultB
  obtain ⟨x',y',two,secondA,secondB,doneA,doneB,frameC,frameD,count2⟩ :=
    retire_wrapper_pair a b (frontA.append pathA) (frontB.append pathB) stageA stageB
      (by rw [stageA.stack,stageB.stack,stack]) (by rw [stageA.point,stageB.point,point])
      extent ia ib fa fb _ _ ca cb da db
      (Crypto.BlsG1Mul.reference_on_curve blsX _ a.curve) (Crypto.BlsG1Mul.reference_on_curve blsX _ b.curve)
  exact ⟨x',y',_,frontA.append (pathA.append secondA),pairedFront.symm ▸ frontB.append (pathB.append secondB),
    scalar_prefix_result atA resultA doneA
      (scalar_preserves_saves stageA frameC (scalar_preserves_saves atA.stage frameA (front_saves a))),
    scalar_prefix_result atB resultB doneB
      (scalar_preserves_saves stageB frameD (scalar_preserves_saves atB.stage frameB (front_saves b))),by simp [scalarPrefixCount,count1,count2]⟩

#print axioms scalar_prefix_pair

end ADXScalar

end Crypto.BlsG1InSubgroup.X86_64
