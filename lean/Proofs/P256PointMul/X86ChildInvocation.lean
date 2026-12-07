import Proofs.P256PointMul.X86ChildFacts

namespace Crypto.P256.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem add_table (base : Val) : PointAdd.X86_64.tableAt (addBase base) = tableAt base := by
  change ({ base := base + 512#64 + 0x1218#64, bytes := 304 } : Crypto.Baseline.Region) =
    { base := base + 0x1418#64, bytes := 304 }
  rw [BitVec.add_assoc]
  rfl

private theorem add_targets {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (i : PointAdd.X86_64.CallIndex) :
    canonical (PointAdd.X86_64.branchTarget (addBase base) i) = true ∧
      canonical (addBase base + BitVec.ofNat 64 (PointAdd.X86_64.linkOffset i)) = true := by
  have target (k : FieldOp) :
      canonical (addBase base + BitVec.ofInt 64 (PointAdd.X86_64.target k)) = true := by
    cases k
    · change canonical (base + 512#64 + 0xd80#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0xf80 (by decide)
    · change canonical (base + 512#64 + 0x1140#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x1340 (by decide)
    · change canonical (base + 512#64 + 0x11b0#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x13b0 (by decide)
  refine ⟨target _, ?_⟩
  have limit : 512 + PointAdd.X86_64.linkOffset i ≤ 0x1548 := by
    revert i
    decide +kernel
  change canonical (base + BitVec.ofNat 64 512 + BitVec.ofNat 64 (PointAdd.X86_64.linkOffset i)) = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact w.addr _ limit

theorem Work.invoke_add {base : Val} {a : Authority} {s t : Cpu} {events}
    (w : Work base a s) (e : ChildEntered .add base s t)
    (path : LinkedReplay (family base) a s events t) :
    PointAdd.X86_64.Invocation (addBase base) a t := by
  have g := Child.geometry .add w e
  have ⟨code, prime, inverse, coefficient⟩ := w.after_push e path
  have first : firstSlot s = PointAdd.X86_64.inputRegion t := firstSlot_address e
  have output : resultSlot .add s = PointAdd.X86_64.outputBuffer t := resultSlot_address e
  have spill : spillSlot .add s = PointAdd.X86_64.reserved t := spillSlot_address e
  have frame : frameSlot .add s = PointAdd.X86_64.frameSpan t := frameSlot_address e
  have link : linkSlot s = PointAdd.X86_64.returnBuffer t := linkSlot_address e
  have second : secondSlot s = PointAdd.X86_64.secondRegion t := secondSlot_address e
  refine ⟨e.pc, e.live, g.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.returnCanonical,
    code (.add .parent), w.executable (.add .parent),
    fun k => code (.add (.field k)), fun k => w.executable (.add (.field k)), add_targets w⟩
  · exact second ▸ g.second
  · exact first ▸ g.input
  · exact output ▸ g.output
  · exact spill ▸ g.stackRead
  · exact spill ▸ g.stackWrite
  · exact link ▸ g.ret
  · exact frame ▸ g.frameValid
  · rw [add_table]
    exact w.table
  · rw [add_table]
    exact w.readonly
  · exact first ▸ frame ▸ g.frameInput
  · exact second ▸ frame ▸ g.frameSecond
  · exact output ▸ frame ▸ g.frameOutput
  · rw [add_table]
    exact frame ▸ g.frameTable
  · rw [add_table]
    exact output ▸ g.outputTable
  · rwa [add_table]
  · rwa [add_table]
  · rwa [add_table]

private theorem double_table (base : Val) : PointDouble.X86_64.tableAt (doubleBase base) = tableAt base := by
  change ({ base := base + 2272#64 + 0xb38#64, bytes := 304 } : Crypto.Baseline.Region) =
    { base := base + 0x1418#64, bytes := 304 }
  rw [BitVec.add_assoc]
  rfl

private theorem double_targets {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (i : PointDouble.X86_64.CallIndex) :
    canonical (PointDouble.X86_64.branchTarget (doubleBase base) i) = true ∧
      canonical (doubleBase base + BitVec.ofNat 64 (PointDouble.X86_64.linkOffset i)) = true := by
  have target (k : FieldOp) :
      canonical (doubleBase base + BitVec.ofInt 64 (PointDouble.X86_64.target k)) = true := by
    cases k
    · change canonical (base + 2272#64 + 0x6a0#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0xf80 (by decide)
    · change canonical (base + 2272#64 + 0xa60#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x1340 (by decide)
    · change canonical (base + 2272#64 + 0xad0#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x13b0 (by decide)
  refine ⟨target _, ?_⟩
  have limit : 2272 + PointDouble.X86_64.linkOffset i ≤ 0x1548 := by
    revert i
    decide +kernel
  change canonical (base + BitVec.ofNat 64 2272 + BitVec.ofNat 64 (PointDouble.X86_64.linkOffset i)) = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact w.addr _ limit

theorem Work.invoke_double {base : Val} {a : Authority} {s t : Cpu} {events}
    (w : Work base a s) (e : ChildEntered .double base s t)
    (path : LinkedReplay (family base) a s events t) :
    PointDouble.X86_64.Invocation (doubleBase base) a t := by
  have g := Child.geometry .double w e
  have ⟨code, prime, inverse, coefficient⟩ := w.after_push e path
  have first : firstSlot s = PointDouble.X86_64.inputRegion t := firstSlot_address e
  have output : resultSlot .double s = PointDouble.X86_64.outputBuffer t := resultSlot_address e
  have spill : spillSlot .double s = PointDouble.X86_64.reserved t := spillSlot_address e
  have frame : frameSlot .double s = PointDouble.X86_64.frameSpan t := frameSlot_address e
  have link : linkSlot s = PointDouble.X86_64.returnBuffer t := linkSlot_address e
  refine ⟨e.pc, e.live, g.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.returnCanonical,
    code (.double .parent), w.executable (.double .parent),
    fun k => code (.double (.field k)), fun k => w.executable (.double (.field k)), double_targets w⟩
  · exact first ▸ g.input
  · exact output ▸ g.output
  · exact spill ▸ g.stackRead
  · exact spill ▸ g.stackWrite
  · exact link ▸ g.ret
  · exact frame ▸ g.frameValid
  · rw [double_table]
    exact w.table
  · rw [double_table]
    exact w.readonly
  · exact first ▸ frame ▸ g.frameInput
  · exact output ▸ frame ▸ g.frameOutput
  · rw [double_table]
    exact frame ▸ g.frameTable
  · rw [double_table]
    exact output ▸ g.outputTable
  · rwa [double_table]
  · rwa [double_table]
  · rwa [double_table]

end Crypto.P256.PointMul.X86_64
