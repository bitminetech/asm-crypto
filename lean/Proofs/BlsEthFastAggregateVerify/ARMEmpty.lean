import Proofs.BlsEthFastAggregateVerify.ARMPublish

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}


open Empty
open Crypto.ARM64.Linked (replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (replay_observes)
variable {fast : Bool}

def scanned (a : State) := runDecoded scanCode (screen a)
def emitted (a : State) := runDecoded publish (scanned a)

attribute [local irreducible] start checked screen scanned emitted

theorem Entry.reads (p : Entry l msg dst base a) :
    ScanReads (screen a).mem ((screen a).readReg64 .x2) := by
  rw [p.screen_regs.signature]
  constructor
  · apply p.frame_screen.access.reads
    simpa [memory] using p.sigRead 0 1 (by decide)
  · exact p.frame_screen.access.reads _ _ (p.sigRead 1 1 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 2 2 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 4 4 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 8 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 16 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 24 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 32 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 40 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 48 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 56 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 64 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 72 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 80 8 (by decide))
  · exact p.frame_screen.access.reads _ _ (p.sigRead 88 8 (by decide))

theorem Entry.scan (p : Entry l msg dst base a) : Scanned (screen a) (scanned a) := by
  unfold scanned
  exact scan_effect _ p.reads

theorem Entry.writable (p : Entry l msg dst base a) :
    (scanned a).mem.canWrite ((scanned a).readReg64 .x4) 8 = true := by
  rw [p.scan.output,p.screen_regs.output,p.scan.memory]
  exact (retained_write_all p.frame_screen.access _ _).trans p.publish

theorem Entry.emit (p : Entry l msg dst base a) : Published (scanned a) (emitted a) := by
  unfold emitted
  exact publish_effect _ p.writable

theorem Entry.published (p : Entry l msg dst base a) :
    memory (emitted a) = (memory (screen a)).write64 l.output (infinityVerdict l (stack a) (memory (screen a))) := by
  rw [memory,p.emit.result,p.scan.value,p.scan.memory,p.scan.output,p.screen_regs.output,p.screen_regs.signature]
  simp only [arm_zero]
  rfl

theorem Entry.empty_pc (p : Entry l msg dst base a) (fit : l.fits) (z : l.keys.count = 0) :
    (screen a).pc = base + 100#64 := by rw [p.screen_pc fit,if_pos z]

theorem Entry.empty_ready (p : Entry l msg dst base a) (fit : l.fits) (z : l.keys.count = 0) :
    Ready l base fast .empty a (emitted a) := by
  have r := p.scan
  have w := p.emit
  refine ⟨?_,w.sp.trans (r.sp.trans p.screen_stack),?_,?_,
    w.live.trans (r.live.trans p.screen_regs.live),?_⟩
  · rw [w.pc,r.pc,p.empty_pc fit z,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · rw [p.published]
    have keep : memory (start a) = memory (screen a) := by unfold screen checked; rfl
    rw [keep]
    exact fun t hit => BlsPairingCheck.outside_store _ _ p.inputs.valid.output t
      (fun h => p.inputs.out t ⟨Stack.local_in p.inputs.room t hit,h⟩)
  · rw [p.published]
    exact p.frame_screen.empty p.inputs fit z
  · have vec := w.vectors.trans r.vectors
    exact (p.screen_fixed (fast := fast)).trans ⟨w.platform.trans r.platform,BlsXmd.ARM64.vector_registers vec,
      fun _ => vec,w.fpsr.trans r.fpsr,w.thread.trans r.thread⟩

def emptyLog (l : Layout) (base sp : Address) :=
  scanEvents (base+100) sp l.signature ++ publishLog (base+224) sp l.output

theorem Entry.empty_run (p : Entry l msg dst base a) (fit : l.fits) (z : l.keys.count = 0) :
    LinkedExecution (imageAt base) (screen a) (emptyLog l base (stack a).body) (emitted a) := by
  have pc := p.empty_pc fit z
  have image := p.image _ (p.frame_screen.effect l)
  have h := p.scan
  have j := p.emit
  have here : (scanned a).pc = base + 224 := by rw [h.pc,pc,BitVec.add_assoc]; rfl
  have loaded : (imageAt base .wrapper).CodeLoaded (scanned a).mem := by rw [h.memory]; exact image
  have left : (runDecoded scanCode (screen a)).status = .Running := by
    have live := h.live.trans p.screen_regs.live
    unfold scanned at live
    exact live
  have right : (runDecoded Empty.publish (scanned a)).status = .Running := by
    have live := j.live.trans (h.live.trans p.screen_regs.live)
    unfold emitted at live
    exact live
  obtain ⟨_,run⟩ := fragment_replay infinity_scan_shape pc image left
  obtain ⟨_,store⟩ := fragment_replay publish_checked here loaded right
  have fst := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) run
    (checkStraightLine_permitted infinity_scan_shape)
  have snd := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) store
    (checkStraightLine_permitted publish_checked)
  rw [replay_observes run,scan_observations _ p.reads,pc,p.screen_stack,p.screen_regs.signature] at fst
  rw [replay_observes store,publish_events _ p.writable,here,h.sp,p.screen_stack,h.output,p.screen_regs.output] at snd
  unfold emptyLog emitted scanned
  unfold scanned at snd
  exact fst.append snd

theorem Entry.empty_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fit : l.fits) (z : l.keys.count = 0) (sp : a.sp = b.sp) :
    ∃ e, List.length e = 49 ∧
      LinkedExecution (imageAt base) a e (emitted a) ∧ LinkedExecution (imageAt base) b e (emitted b) := by
  obtain ⟨e,n,r,t⟩ := p.screen_pair q fit sp
  have right := q.empty_run fit z
  have eq : stack a = stack b := by simp [stack,sp]
  rw [← eq] at right
  refine ⟨_,?_,r.append (p.empty_run fit z),t.append right⟩
  rw [List.length_append,n]
  rfl

#print axioms Entry.reads
#print axioms Entry.scan
#print axioms Entry.writable
#print axioms Entry.emit
#print axioms Entry.published
#print axioms Entry.empty_pc
#print axioms Entry.empty_ready
#print axioms Entry.empty_run
#print axioms Entry.empty_pair

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
