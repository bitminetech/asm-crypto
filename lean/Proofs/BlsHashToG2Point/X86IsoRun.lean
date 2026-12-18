import Proofs.BlsHashToG2Point.X86IsoSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.IsoCall

open Crypto.BlsIsoMapG2.X86_64
variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsIsoMapG2.X86_64.Ambient (Call)

private def clippedAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scope c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scope c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ i : BlsIsoMapG2.X86_64.Image, (i.region c.cpu).Contains p⟩

theorem disjoint {base : Val} (c : Call base) (p : Val) :
    (clippedAuthority c).executable p → ¬(clippedAuthority c).writable p :=
  fun h w => c.separated p w.2 (.inl h.2)

def clipped {base : Val} (c : Call base) : Invocation base := by
  refine {
    cpu := c.cpu
    pc := c.pc
    live := c.live
    codeLoaded := c.codeLoaded
    codeValid := c.codeValid
    stackAvailable := c.stackAvailable
    stackAligned := c.stackAligned
    inputAligned := c.inputAligned
    outputAligned := c.outputAligned
    inputValid := c.inputValid
    outputValid := c.outputValid
    incomingValid := c.incomingValid
    addValid := c.addValid
    negValid := c.negValid
    poolValid := c.poolValid
    exponentValid := c.exponentValid
    oneValid := c.oneValid
    poolAligned := c.poolAligned
    exponentAligned := c.exponentAligned
    arithmeticValid := c.arithmeticValid
    arithmeticMatch := c.arithmeticMatch
    arithmeticInverse := c.arithmeticInverse
    inputOutput := c.inputOutput
    inputStack := c.inputStack
    outputStack := c.outputStack
    separated := c.separated
    canonicalTarget := c.canonicalTarget
    canonicalLink := c.canonicalLink
    returnCanonical := c.returnCanonical
    readInput := ?_
    readStack := ?_
    writeStack := ?_
    readOutput := ?_
    writeOutput := ?_
    readIncoming := ?_
    readConstants := ?_
    exponentMatch := c.exponentMatch
    oneMatch := c.oneMatch
    addMatch := c.addMatch
    negMatch := c.negMatch
    poolMatch := c.poolMatch
    inverseMatch := c.inverseMatch
    parameters := c.parameters
    authority := clippedAuthority c
    codeRights := ?_
    wx := disjoint c
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩ }
  · intro i
    refine ⟨?_, disjoint c⟩
    intro j fits
    exact ⟨(c.executeCode i j fits).1, (c.executeCode i j fits).2, i,
      caller_region_contains_offset _ (c.codeValid i) j fits⟩
  · exact fun b p h => ⟨(c.readInput b p h).1, (c.readInput b p h).2, .inl (.inr (.inr (.inr ⟨b, h⟩)))⟩
  · exact fun p h => ⟨(c.readStack p h).1, (c.readStack p h).2, .inr (.inr h)⟩
  · exact fun p h => ⟨(c.writeStack p h).1, (c.writeStack p h).2, .inr h⟩
  · exact fun p h => ⟨(c.readOutput p h).1, (c.readOutput p h).2, .inr (.inl h)⟩
  · exact fun p h => ⟨(c.writeOutput p h).1, (c.writeOutput p h).2, .inl h⟩
  · exact fun p h => ⟨(c.readIncoming p h).1, (c.readIncoming p h).2, .inl (.inr (.inr (.inl h)))⟩
  · exact fun p h => ⟨(c.readConstants p h).1, (c.readConstants p h).2, .inl (.inr (.inl h))⟩


theorem sub {base : Val} (c : Call base) : Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem lift_serial {start s t : Cpu} {a b : Authority} {trace : List Event}
    (rights : Subset a b) (run : Path start a s trace t) :
    Path start b s trace t := by
  induction run with
  | nil => exact .nil _
  | call site off live fetch pos target grants _ ih =>
    exact .call site off live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (field_weaken rights p) ih
  | multiply pc p _ ih => exact .multiply pc (weaken_replay rights p) ih
  | add pc p _ ih => exact .add pc (weaken_replay rights p) ih
  | subtract pc p _ ih => exact .subtract pc (weaken_replay rights p) ih
  | square pc p _ ih => exact .square pc (weaken_replay rights p) ih
  | inverse p _ ih => exact .inverse (weaken_replay rights p) ih


variable {l : Layout} {k : Fin 2} {base : Address} {auth : Authority} {s t : Cpu}

structure Run (h : Setup l k base auth s) (log : List Event) (t : Cpu) : Prop where
  path : Path s auth s log t
  serial : SerialResult (clipped (invoke h)) t
  result : l.iso k (byteView s.mem) (byteView t.mem)

theorem run (h : Setup l k base auth s) {log : List Event}
    (path : Path s (clipped (invoke h)).authority s log t)
    (val : SerialResult (clipped (invoke h)) t) : Run h log t := by
  refine ⟨lift_serial (sub (invoke h)) path,val,?_⟩
  have eq : outputValue s t = BlsIsoMapG2.reference (inputValue s) := val.value
  have convert : inputValue s = (fun i => BlsIsoMapG2.read (layout s) (byteView s.mem) (.input i)) := funext (fun i => pair_read (layout s) s.mem (.input i))
  rw [convert,outputValue,pair_read,pair_read,pair_read] at eq
  refine iso_result h.input_base h.output_base eq (h.room.frame _ ?_)
  intro p stk dst
  rw [← h.output_eq] at dst
  have same : t.mem.read p = s.mem.read p := val.frame p stk dst
  change some (none,t.mem.read p) = some (none,s.mem.read p)
  rw [same]

theorem pair (a : Setup l k base auth s) (b : Setup l k base auth t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ u v log, log.length ≤ instructionBound ∧ Run a log u ∧ Run b log v := by
  obtain ⟨u,v,e,size,p,q,r,w⟩ := paired (clipped (invoke a)) (clipped (invoke b))
    ⟨a.src.trans b.src.symm,a.dst.trans b.dst.symm,sp,link⟩
  exact ⟨u,v,e,size,run a p r,run b q w⟩

#print axioms disjoint
#print axioms sub
#print axioms lift_serial
#print axioms run
#print axioms pair

end Crypto.BlsHashToG2Point.X86_64.IsoCall
