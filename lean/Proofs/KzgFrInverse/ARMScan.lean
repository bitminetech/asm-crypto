import Proofs.KzgFrInverse.ARMControlFrame

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Kzg.FrPow (ExponentWords inverseWords)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

structure ExponentMemory (s : State) (e : ExponentWords := inverseWords) : Prop where
  readable : ∀ index : Nat, index < 256 → s.mem.canRead (exponentAddress s index) 8 = true
  literal : ∀ index : Nat, index < 256 → s.mem.read64 (exponentAddress s index) = e.word (index / 64)

theorem ExponentMemory.keep {s t : State} {e : ExponentWords} (grant : ExponentMemory s e)
    (pointer : t.readReg64 .x20 = s.readReg64 .x20) (cells : t.mem = s.mem) : ExponentMemory t e := by
  constructor
  · intro i bound
    simpa only [cells, exponentAddress, pointer] using grant.readable i bound
  · intro i bound
    simpa only [cells, exponentAddress, pointer] using grant.literal i bound

def testedFor (e : ExponentWords) (site : BitSite) (s : State) (index : Nat) : State :=
  execute site.instruction (checkedBitFor e s index)

abbrev tested := testedFor inverseWords

def scanFirst (s : State) : State := tested .scan s 255
def scanSecond (s : State) : State := runDecoded scanLatch (scanFirst s)
def scanResult (s : State) : State := tested .scan (scanSecond s) 254

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem fixed_scan {base : Word} {s : State} (site : s.pc = powerBase base + 0x60#64)
    (loaded : (imageAt base .power).CodeLoaded s.mem)
    (counter : s.readReg64 .x21 = 255#64) (grants : ExponentMemory s) (live : s.status = .Running) :
    (∃ events, LinkedExecution (imageAt base) s events (scanResult s)) ∧
      (scanResult s).pc = powerBase base + 0x7c#64 ∧
      (scanResult s).readReg64 .x21 = 254#64 ∧ ControlFrame s (scanResult s) := by
  obtain ⟨⟨first, begin⟩, firstPC, firstMem, firstStatus⟩ :=
    BitSite.path .scan (i := 255) site loaded (by decide) counter
      (grants.readable 255 (by decide)) (grants.literal 255 (by decide)) live
  have atLatch : (scanFirst s).pc = powerBase base + 0x70#64 := by
    change (tested .scan s 255).pc = _
    change (tested .scan s 255).pc = _ at firstPC
    rw [firstPC]
    simp only [BitSite.next, leading_scan_bit, Bool.false_eq_true, if_false, site, BitVec.add_assoc]
    rfl
  have counterAtLatch : (scanFirst s).readReg64 .x21 = 255#64 :=
    (BitSite.frame .scan s 255).2.trans counter
  have frameFirst : ControlFrame s (scanFirst s) := (BitSite.frame .scan s 255).1
  obtain ⟨secondPC, secondCounter, _, secondStatus⟩ :=
    scan_latch (scanFirst s) (255 : Fin 256) counterAtLatch
  have restart : (scanSecond s).pc = powerBase base + 0x60#64 := by
    change (runDecoded scanLatch (scanFirst s)).pc = _
    rw [secondPC, if_pos (by decide), atLatch, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have secondReady : (scanSecond s).readReg64 .x21 = 254#64 := by
    change (runDecoded scanLatch (scanFirst s)).readReg64 .x21 = _
    rw [secondCounter, counterAtLatch]
    rfl
  have secondLive : (scanSecond s).status = .Running := secondStatus.trans (firstStatus.trans live)
  have loadedFirst : (imageAt base .power).CodeLoaded (scanFirst s).mem := begin.keeps_code loaded
  obtain ⟨latchEvents, middle⟩ := fragment_replay scan_latch_fetched atLatch loadedFirst secondLive
  have middlePath := replay_linked (imageAt := imageAt base) (routine := Image.power) middle
    (checkStraightLine_permitted scan_latch_fetched)
  have rebinding := middlePath.keeps_code loadedFirst
  have frameSecond : ControlFrame (scanFirst s) (scanSecond s) := latch_frame _ 20
  have again : ExponentMemory (scanSecond s) := grants.keep
    (frameSecond.exponent.trans frameFirst.exponent) (frameSecond.memory.trans frameFirst.memory)
  obtain ⟨⟨finishEvents, finish⟩, finishPC, _, _⟩ :=
    BitSite.path .scan (i := 254) restart rebinding (by decide) secondReady
      (again.readable 254 (by decide)) (again.literal 254 (by decide)) secondLive
  have frameFinish := BitSite.frame .scan (scanSecond s) 254
  refine ⟨⟨_, (begin.append middlePath).append finish⟩, ?_, frameFinish.2.trans secondReady,
    ⟨frameFinish.1.pointer.trans (frameSecond.pointer.trans frameFirst.pointer),
      frameFinish.1.exponent.trans (frameSecond.exponent.trans frameFirst.exponent),
      frameFinish.1.stack.trans (frameSecond.stack.trans frameFirst.stack),
      frameFinish.1.memory.trans (frameSecond.memory.trans frameFirst.memory),
      frameFinish.1.status.trans (frameSecond.status.trans frameFirst.status)⟩⟩
  change (tested .scan (scanSecond s) 254).pc = _
  change (tested .scan (scanSecond s) 254).pc = _ at finishPC
  rw [finishPC]
  simp only [BitSite.next, second_scan_bit, if_pos rfl, restart, BitVec.add_assoc]
  rfl

end Crypto.Kzg.FrInverse.ARM64
