import Proofs.KzgFrInverse.ARMPublicLoop

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

structure ScanReady (base : Word) (s : State) : Prop where
  pc : s.pc = powerBase base + 0x60#64
  loaded : (imageAt base .power).CodeLoaded s.mem
  exponent : ExponentMemory s
  counter : s.readReg64 .x21 = 255#64
  live : s.status = .Running

structure AfterFirstScan (base : Word) (s : State) : Prop where
  pc : (scanFirst s).pc = powerBase base + 0x70#64
  loaded : (imageAt base .power).CodeLoaded (scanFirst s).mem
  counter : (scanFirst s).readReg64 .x21 = 255#64
  live : (scanFirst s).status = .Running
  frame : ControlFrame s (scanFirst s)

private theorem scan_first {base : Word} {s : State} (ready : ScanReady base s) : AfterFirstScan base s := by
  obtain ⟨⟨_, walk⟩, next, _, live⟩ := BitSite.path .scan (i := 255) ready.pc ready.loaded
    (by decide) ready.counter (ready.exponent.readable _ (by decide)) (ready.exponent.literal _ (by decide)) ready.live
  have phase := BitSite.frame .scan s 255
  refine ⟨?_, walk.keeps_code ready.loaded, phase.2.trans ready.counter, live.trans ready.live, phase.1⟩
  change (tested .scan s 255).pc = _
  change (tested .scan s 255).pc = _ at next
  rw [next]
  simp only [BitSite.next, leading_scan_bit, Bool.false_eq_true, if_false, ready.pc, BitVec.add_assoc]
  rfl

structure AfterLatch (base : Word) (s : State) : Prop where
  pc : (scanSecond s).pc = powerBase base + 0x60#64
  counter : (scanSecond s).readReg64 .x21 = 254#64
  exponent : ExponentMemory (scanSecond s)
  live : (scanSecond s).status = .Running
  frame : ControlFrame (scanFirst s) (scanSecond s)

private theorem scan_latched {base : Word} {s : State} (ready : ScanReady base s)
    (first : AfterFirstScan base s) : AfterLatch base s := by
  have step := scan_latch (scanFirst s) (255 : Fin 256) first.counter
  have frame : ControlFrame (scanFirst s) (scanSecond s) := latch_frame _ 20
  refine ⟨?_, ?_, ready.exponent.keep (frame.exponent.trans first.frame.exponent)
    (frame.memory.trans first.frame.memory), frame.status.trans first.live, frame⟩
  · change (runDecoded scanLatch (scanFirst s)).pc = _
    rw [step.1, if_pos (by decide), first.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change (runDecoded scanLatch (scanFirst s)).readReg64 .x21 = _
    rw [step.2.1, first.counter]
    rfl

theorem paired_scan {base : Word} {s t : State} (left : ScanReady base s) (right : ScanReady base t)
    (stack : s.sp = t.sp) (ptr : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ events, events.length = 10 ∧ LinkedExecution (imageAt base) s events (scanResult s) ∧
      LinkedExecution (imageAt base) t events (scanResult t) := by
  have l := scan_first left
  have r := scan_first right
  obtain ⟨a, countA, lTest, rTest⟩ := BitSite.paired_test .scan (255 : Fin 256) left.pc right.pc left.loaded right.loaded
    stack ptr left.counter right.counter left.exponent right.exponent left.live right.live
  have sp := l.frame.stack.trans (stack.trans r.frame.stack.symm)
  have ep := l.frame.exponent.trans (ptr.trans r.frame.exponent.symm)
  obtain ⟨b, countB, lLatch, rLatch⟩ := LatchSite.paired .scan (255 : Fin 256)
    l.pc r.pc sp l.counter r.counter l.loaded r.loaded l.live r.live
  have lc := scan_latched left l
  have rc := scan_latched right r
  have sp2 := lc.frame.stack.trans (sp.trans rc.frame.stack.symm)
  have ep2 := lc.frame.exponent.trans (ep.trans rc.frame.exponent.symm)
  have lCode : (imageAt base .power).CodeLoaded (scanSecond s).mem := lLatch.keeps_code l.loaded
  have rCode : (imageAt base .power).CodeLoaded (scanSecond t).mem := rLatch.keeps_code r.loaded
  obtain ⟨k, countK, lLast, rLast⟩ := BitSite.paired_test .scan (254 : Fin 256) lc.pc rc.pc lCode rCode
    sp2 ep2 lc.counter rc.counter lc.exponent rc.exponent lc.live rc.live
  have length : ((a ++ b) ++ k).length = 10 := by rw [List.length_append, List.length_append, countA, countB, countK]
  exact ⟨(a ++ b) ++ k, length, (lTest.append lLatch).append lLast, (rTest.append rLatch).append rLast⟩

end Crypto.Kzg.FrInverse.ARM64
