import Proofs.BlsG1InSubgroup.X86PointFrame

namespace Crypto.BlsG1InSubgroup.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000

def frontCapture (s : Cpu) : Cpu := execute captureCode s
def frontProbe (s : Cpu) : Cpu := execute Probe.inputZ.code (frontCapture s)
def frontState (s : Cpu) : Cpu := execute inputMarkers (frontProbe s)

def frontEvents (s : Cpu) : List Event :=
  wrapperEvents captureCode s ++ (wrapperEvents Probe.inputZ.code (frontCapture s) ++ wrapperEvents inputMarkers (frontProbe s))

structure FrontResult {adx : Bool} {base : Val} (c : Invocation adx base) : Prop where
  stage : AtScalar c false (frontState c.cpu)
  destination : (frontState c.cpu).regs.get .rbp = c.cpu.regs.get .rsi
  infinity : (frontState c.cpu).getReg .b .r12 = boolWord ((frontProbe c.cpu).regs.get .rax == 0#64)
  probe : ProbeEffect .inputZ (frontCapture c.cpu) (frontProbe c.cpu)

theorem front_replay {adx : Bool} {base : Val} (c : Invocation adx base) :
    LinkedReplay (linkedFamily adx base) c.clipped c.cpu (frontEvents c.cpu) (frontState c.cpu) ∧
      FrontResult c := by
  have captured : Captured c.cpu (frontCapture c.cpu) := capture_effect c.cpu c.live
  have probed : ProbeEffect .inputZ (frontCapture c.cpu) (frontProbe c.cpu) :=
    Probe.inputZ.effect _ captured.live
  obtain ⟨_,capture,captureCount,captureObserved⟩ := wrapper_replay (checked_capture adx)
    (by simpa only [BitVec.add_zero] using c.entry) (c.loaded .wrapper) (c.code_rights .wrapper)
    (wrapper_data_of_grants c.capture_data) captured.live
  rw [captureObserved] at capture
  have pathCapture := lift_wrapper capture
  have capturePC : (frontCapture c.cpu).rip = base + BitVec.ofNat 64 Probe.inputZ.start := by
    rw [captured.pc,c.entry]
    rfl
  have operand : ∀ j < 48, canonical ((frontCapture c.cpu).regs.get Probe.inputZ.source +
      Probe.inputZ.offset + BitVec.ofNat 64 j) = true ∧ c.clipped.readable
        ((frontCapture c.cpu).regs.get Probe.inputZ.source + Probe.inputZ.offset + BitVec.ofNat 64 j) := by
    intro j size
    change _ ∧ c.clipped.readable ( (frontCapture c.cpu).regs.get .rbx + 96#64 + BitVec.ofNat 64 j)
    rw [show Probe.inputZ.source = .rbx from rfl,show Probe.inputZ.offset = 96#64 from rfl,captured.point]
    apply c.input_read
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 96 = 96#64 from rfl,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.inputValid _ (by change 96+j < 144; omega)
  obtain ⟨_,probe,_,probeObserved⟩ := wrapper_replay (checked_probe adx .inputZ) capturePC
    (c.image_after pathCapture .wrapper) (c.code_rights .wrapper)
    (wrapper_data_of_grants (Probe.inputZ.data _ _ captured.live operand)) probed.live
  rw [probeObserved] at probe
  have pathProbe := pathCapture.append (lift_wrapper probe)
  have markerPC : (frontProbe c.cpu).rip = base + BitVec.ofNat 64 71 := by
    rw [probed.pc,capturePC]
    change base + 23#64 + 4#64 + 44#64 = base + 71#64
    bv_omega
  have mark := input_marker_frame (frontProbe c.cpu) probed.live
  obtain ⟨_,marker,_,markerObserved⟩ := wrapper_replay (checked_markers adx).1 markerPC
    (c.image_after pathProbe .wrapper) (c.code_rights .wrapper) (marker_data _ _).1 mark.2.1
  rw [markerObserved] at marker
  refine ⟨pathCapture.append ((lift_wrapper probe).append (lift_wrapper marker)),⟨⟨?_,mark.2.1,?_,?_⟩,?_,input_marker _ probed.live,probed⟩⟩
  · change (execute inputMarkers (frontProbe c.cpu)).rip = _
    rw [mark.2.2.1,markerPC]
    change base + 71#64 + 7#64 = base + 78#64
    bv_omega
  · exact (mark.2.2.2 .rsp (by decide)).trans ((probed.saved .rsp (by decide) (by decide)).trans captured.stack)
  · exact (mark.2.2.2 .rbx (by decide)).trans ((probed.saved .rbx (by decide) (by decide)).trans captured.point)
  · exact (mark.2.2.2 .rbp (by decide)).trans ((probed.saved .rbp (by decide) (by decide)).trans captured.destination)

theorem front_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (point : s.regs.get .rdi = t.regs.get .rdi) (ls : s.ms = none) (lt : t.ms = none) :
    frontEvents s = frontEvents t := by
  have a : Captured s (frontCapture s) := capture_effect s ls
  have b : Captured t (frontCapture t) := capture_effect t lt
  have ca : (frontCapture s).rip = (frontCapture t).rip := by rw [a.pc,b.pc,pc]
  have x : ProbeEffect .inputZ (frontCapture s) (frontProbe s) := Probe.inputZ.effect _ a.live
  have y : ProbeEffect .inputZ (frontCapture t) (frontProbe t) := Probe.inputZ.effect _ b.live
  have qa : (frontProbe s).rip = (frontProbe t).rip := by rw [x.pc,y.pc,ca]
  have qaReg : (frontCapture s).regs.get Probe.inputZ.source = (frontCapture t).regs.get Probe.inputZ.source :=
    a.point.trans (point.trans b.point.symm)
  simp only [frontEvents,capture_public_events pc sp ls lt, Probe.inputZ.public_events ca qaReg a.live b.live,
    (markers_public qa x.live y.live).1]

#print axioms front_replay
#print axioms front_public

end Crypto.BlsG1InSubgroup.X86_64
