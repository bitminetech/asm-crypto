import Proofs.Secp256k1PointMul.X86ChildFacts

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 20000
set_option maxHeartbeats 3600000

private theorem stack_aligned {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (off : Nat) (ha : off % 8 = 0) : (s.regs.get .rsp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h := w.aligned
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_table (base : Val) : PointAdd.X86_64.tableAt (addBase base) = tableAt base := by
  change ({ base := base + 512#64 + 0xf08#64, bytes := 304 } : Crypto.Baseline.Region) =
    { base := base + 0x1108#64, bytes := 304 }
  rw [BitVec.add_assoc]
  rfl

private theorem add_targets {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (i : PointAdd.X86_64.CallIndex) :
    canonical (PointAdd.X86_64.branchTarget (addBase base) i) = true ∧
      canonical (addBase base + BitVec.ofNat 64 (PointAdd.X86_64.linkOffset i)) = true := by
  have target (k : FieldOp) :
      canonical (addBase base + BitVec.ofInt 64 (PointAdd.X86_64.target k)) = true := by
    cases k
    · change canonical (base + 512#64 + 0xa60#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0xc60 (by decide)
    · change canonical (base + 512#64 + 0xe30#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x1030 (by decide)
    · change canonical (base + 512#64 + 0xea0#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x10a0 (by decide)
  refine ⟨target _, ?_⟩
  have limit : 512 + PointAdd.X86_64.linkOffset i ≤ 0x1238 := by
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
  have first : firstSlot .add s = PointAdd.X86_64.inputRegion t := firstSlot_address e
  have output : resultSlot .add s = PointAdd.X86_64.outputBuffer t := resultSlot_address e
  have spill : spillSlot .add s = PointAdd.X86_64.reserved t := spillSlot_address e
  have frame : frameSlot .add s = PointAdd.X86_64.frameSpan t := frameSlot_address e
  have link : linkSlot s = PointAdd.X86_64.returnBuffer t := linkSlot_address e
  have second : secondSlot s = PointAdd.X86_64.secondRegion t := secondSlot_address e
  refine ⟨e.pc, e.live, g.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.returnCanonical,
    code (.add .parent), w.executable (.add .parent),
    fun k => code (.add (.field k)), fun k => w.executable (.add (.field k)), add_targets w⟩
  · exact second ▸ g.second
  · rw [← output, ← first]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 856; decide)
  · rw [← output, ← second]
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ w.readable.valid (by decide) (by change _ ≤ 856; decide)
  · change (t.regs.get .rdi).toNat % 8 = 0
    rw [e.first]; exact stack_aligned w 96 (by decide)
  · change (t.regs.get .rsi).toNat % 8 = 0
    rw [e.second rfl]; exact stack_aligned w 192 (by decide)
  · change (t.regs.get (Child.add.outReg)).toNat % 8 = 0
    rw [e.result]; exact stack_aligned w 0 (by decide)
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
  · rw [add_table]; exact prime
  · rw [add_table]; exact inverse
  · rw [add_table]; exact coefficient

private theorem double_table (base : Val) : PointDouble.X86_64.tableAt (doubleBase base) = tableAt base := by
  change ({ base := base + 1920#64 + 0x988#64, bytes := 304 } : Crypto.Baseline.Region) =
    { base := base + 0x1108#64, bytes := 304 }
  rw [BitVec.add_assoc]
  rfl

private theorem double_targets {base : Val} {a : Authority} {s : Cpu} (w : Work base a s)
    (i : PointDouble.X86_64.CallIndex) :
    canonical (PointDouble.X86_64.branchTarget (doubleBase base) i) = true ∧
      canonical (doubleBase base + BitVec.ofNat 64 (PointDouble.X86_64.linkOffset i)) = true := by
  have target (k : FieldOp) :
      canonical (doubleBase base + BitVec.ofInt 64 (PointDouble.X86_64.target k)) = true := by
    cases k
    · change canonical (base + 1920#64 + 0x4e0#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0xc60 (by decide)
    · change canonical (base + 1920#64 + 0x8b0#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x1030 (by decide)
    · change canonical (base + 1920#64 + 0x920#64) = true
      simpa only [BitVec.add_assoc] using w.addr 0x10a0 (by decide)
  refine ⟨target _, ?_⟩
  have limit : 1920 + PointDouble.X86_64.linkOffset i ≤ 0x1238 := by
    revert i
    decide +kernel
  change canonical (base + BitVec.ofNat 64 1920 + BitVec.ofNat 64 (PointDouble.X86_64.linkOffset i)) = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact w.addr _ limit

theorem Work.invoke_double {base : Val} {a : Authority} {s t : Cpu} {events}
    (w : Work base a s) (e : ChildEntered .double base s t)
    (path : LinkedReplay (family base) a s events t) :
    PointDouble.X86_64.Invocation (doubleBase base) a t := by
  have g := Child.geometry .double w e
  have ⟨code, prime, inverse, coefficient⟩ := w.after_push e path
  have first : firstSlot .double s = PointDouble.X86_64.inputRegion t := firstSlot_address e
  have output : resultSlot .double s = PointDouble.X86_64.outputBuffer t := resultSlot_address e
  have spill : spillSlot .double s = PointDouble.X86_64.reserved t := spillSlot_address e
  have frame : frameSlot .double s = PointDouble.X86_64.frameSpan t := frameSlot_address e
  have link : linkSlot s = PointDouble.X86_64.returnBuffer t := linkSlot_address e
  refine ⟨e.pc, e.live, g.aligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.returnCanonical,
    code (.double .parent), w.executable (.double .parent),
    fun k => code (.double (.field k)), fun k => w.executable (.double (.field k)), double_targets w⟩
  · rw [← output, ← first]
    have rev := Crypto.HMACSHA256.regionSlices_disjoint (workspace s) 568 96 664 96 w.readable.valid (by decide) (by change _ ≤ 856; decide)
    exact fun p h => rev p ⟨h.2,h.1⟩
  · change (t.regs.get .rdi).toNat % 8 = 0
    rw [e.first]; exact stack_aligned w 0 (by decide)
  · change (t.regs.get (Child.double.outReg)).toNat % 8 = 0
    rw [e.result]; exact stack_aligned w 96 (by decide)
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
  · rw [double_table]; exact prime
  · rw [double_table]; exact inverse
  · rw [double_table]; exact coefficient

end Crypto.Secp256k1.PointMul.X86_64
