import Proofs.BlsEthAggregatePubkeys.ARMDecision

namespace Crypto.BlsEthAggregatePubkeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Double (pointValue coordinates)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

def compressEntry (x : State) := Child.compress.entered (runDecoded compressArgs x)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem compressArgs_events (s : State) :
    decodedEvents compressArgs s = setupEvents s.sp s.pc 2 := by
  rw [compressArgs_bytes]
  rfl

theorem success_events (s : State) :
    decodedEvents success s = setupEvents s.sp s.pc 1 := by
  rw [success_bytes]
  rfl

def compressTrace (base sp : Address) := setupEvents sp (base+48#64) 2 ++
  [⟨base+56#64,compressBase base,sp,sp,[]⟩]

structure AtCompress (base : Address) (s t : State) : Prop where
  pc : t.pc = compressBase base
  link : t.readReg64 .lr = base+60#64
  stack : t.sp = (layoutAt s).low
  live : t.status = .Running
  output : t.readReg64 .x1 = s.readReg64 .x1
  input : t.readReg64 .x0 = (layoutAt s).low
  canonical : BlsG1Neg.Valid (BlsG1Compress.ARM64.point t)
  spec : reference (list s) = .ok (BlsG1Compress.reference (BlsG1Compress.ARM64.point t))
  frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.cells p = s.mem.cells p
  saved : ∀ p, (layoutAt s).savedArea.Contains p → t.mem.cells p = (launch base s).mem.cells p

variable {base : Address} {s x t : State}


def acceptedTrace (base sp : Address) :=
  [⟨base+44#64,base+48#64,sp,sp,[]⟩] ++ compressTrace base sp

theorem to_compress (r : Resources base s) (h : Aggregated base s t) (ok : status (list s) = 0#64)
    (code : (wrapper base).CodeLoaded t.mem) :
    let u := compressEntry (runDecoded gate t)
    LinkedExecution (imageAt base) t (acceptedTrace base (layoutAt s).low) u ∧ AtCompress base s u := by
  obtain ⟨step,next⟩ := gate_segment _ h.pc h.stack h.live (h.code.trans ok) code
  have dst : destination base 0#64 = base + 48#64 := rfl
  rw [dst] at step next
  let x := runDecoded gate t
  have pc : x.pc = base+48#64 := by unfold x;rw [next];rfl
  have live : x.status = .Running := by unfold x;rw [next];exact h.live
  have sp0 : x.sp = (layoutAt s).low := by unfold x;rw [next];exact h.stack
  have saved : x.readReg64 .x20 = s.readReg64 .x1 := by unfold x;rw [next];exact h.dest
  have same : x.mem = t.mem := by unfold x;rw [next];rfl
  obtain ⟨point,out,mem,sp,pos,l⟩ := compressArgs_effect x
  have first := segment fragments.2.2.2.1 pc (step.keeps_code code) (l.trans live)
  rw [compressArgs_events,pc,sp0] at first
  have atCall : (runDecoded compressArgs x).pc = base+BitVec.ofNat 64 Child.compress.site := by
    rw [pos,pc,BitVec.add_assoc];rfl
  have last := Child.compress.replay atCall (first.keeps_code (step.keeps_code code)) (l.trans live)
  rw [Child.events_eq _ base _ atCall,sp,sp0] at last
  obtain ⟨entry,link,stack,src,dst,_,_,m,alive⟩ := Child.compress.effect base _ atCall
  have ptr := (src.trans point).trans sp0
  have eq := m.trans (mem.trans same)
  obtain ⟨p,valid⟩ := accepted _ ok
  have val := compress_point valid (h.value p valid)
  have repr : BlsG1Compress.ARM64.point (compressEntry x) = BlsG1Double.readPoint t.mem (layoutAt s).low := by
    change BlsG1Double.readPoint (compressEntry x).mem ((compressEntry x).readReg64 .x0) = _
    rw [compressEntry,eq,ptr]
  refine ⟨step.append (first.append last),entry,link,stack.trans (sp.trans sp0),alive.trans (l.trans live),
    dst.trans (out.trans saved),ptr,?_,?_,?_,?_⟩
  · rw [repr];exact val.1
  · rw [repr];exact val.2
  · rw [compressEntry,eq];exact h.frame
  · rw [compressEntry,eq];exact h.saved

end Crypto.BlsEthAggregatePubkeys.ARM64
