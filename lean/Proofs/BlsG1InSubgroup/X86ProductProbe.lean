import Proofs.BlsG1InSubgroup.X86FieldSeed

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.X86_64 (byteView Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Double (readPoint pointValue point_value coordinates decode decode_coordinates)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1 blsX)

set_option maxRecDepth 16000

def multipliedPoint (p : G1 Fp) : G1 Fp :=
  Crypto.BlsG1Mul.reference blsX (Crypto.BlsG1Mul.reference blsX p)

structure FieldPosition {adx : Bool} {base : Val} (c : Invocation adx base) (s : Cpu) (gate : Bool) : Prop where
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 392#64
  point : s.regs.get .rbx = c.cpu.regs.get .rdi
  destination : s.regs.get .rbp = c.cpu.regs.get .rsi
  inputInf : s.getReg .b .r12 = boolWord (initialPoint c).isInfinity
  gating : s.getReg .b .r13 = boolWord gate
  savedArea : SavedRegisters c.cpu s

theorem FieldPosition.after_call {adx : Bool} {base : Val} {c : Invocation adx base}
    {s t : Cpu} {site op gate} (before : FieldPosition c s gate) (stage : AtField c site s) (after : WrapperFieldEffect c site op s t) :
    FieldPosition c t gate := by
  refine ⟨after.live,after.stack.trans before.stack,(after.saved 0).trans before.point,
    (after.saved 1).trans before.destination,?_,?_,after.saved_area stage before.savedArea⟩
  · exact (congrArg (Value.trunc .b) (after.saved 2)).trans before.inputInf
  · exact (congrArg (Value.trunc .b) (after.saved 3)).trans before.gating

attribute [local irreducible] execute readPoint pointValue fromFp

set_option maxHeartbeats 1400000 in
theorem input_mark_correct {adx : Bool} {base : Val} (c : Invocation adx base) :
    (frontState c.cpu).getReg .b .r12 = boolWord (initialPoint c).isInfinity := by
  obtain ⟨run,result⟩ := front_replay c
  have stable := c.input_after run
  have captured : Captured c.cpu (frontCapture c.cpu) := capture_effect c.cpu c.live
  have memory : (frontState c.cpu).mem = (frontCapture c.cpu).mem :=
    (input_marker_frame _ result.probe.live).1.trans result.probe.memory
  have here : readPoint (byteView (frontCapture c.cpu).mem) ((frontCapture c.cpu).regs.get .rbx) =
      readPoint (byteView c.cpu.mem) (c.cpu.regs.get .rdi) := by
    exact (congrArg₂ readPoint (congrArg byteView memory.symm) captured.point).trans stable
  have encoded := decode_coordinates _ c.canonicalPoint
  have native := point_value (byteView (frontCapture c.cpu).mem) ((frontCapture c.cpu).regs.get .rbx)
  have input : pointValue (byteView (frontCapture c.cpu).mem) ((frontCapture c.cpu).regs.get .rbx) =
      coordinates (initialPoint c) := native.trans ((congrArg (fun q => (EthLib.Base.ByteOrder.ofLE q.x,
        EthLib.Base.ByteOrder.ofLE q.y,EthLib.Base.ByteOrder.ofLE q.z)) here).trans encoded.symm)
  have value : fieldValue (byteView (frontCapture c.cpu).mem) (Probe.inputZ.operand.value base (frontCapture c.cpu)) =
      fromFp (initialPoint c).z := by
    have v := congrArg (fun r : Nat × Nat × Nat => r.2.2) input
    unfold pointValue coordinates at v
    exact v
  rw [result.infinity,probe_zero result.probe value]
  rfl

def productStage (s : Cpu) : Cpu := execute productMarkers (execute Probe.productZ.code s)

def productEvents (s : Cpu) : List Event :=
  wrapperEvents Probe.productZ.code s ++ wrapperEvents productMarkers (execute Probe.productZ.code s)

set_option maxHeartbeats 1000000 in
theorem product_replay {adx : Bool} {base : Val} (c : Invocation adx base)
    {s : Cpu} {events : List Event} (prefixRun : LinkedReplay (linkedFamily adx base) c.clipped c.cpu events s)
    (scalar : ScalarPrefixResult c s) (image : FieldImage c)
    (betaLoaded : fieldValue (byteView c.cpu.mem) (betaRegion base).base = fromFp G1.beta) :
    LinkedReplay (linkedFamily adx base) c.clipped s (productEvents s) (productStage s) ∧
      (productStage s).rip = base + 180#64 ∧ FieldPosition c (productStage s) (!(multipliedPoint (initialPoint c)).isInfinity) ∧
      Realizes base (productStage s) (initialValues (initialPoint c) (multipliedPoint (initialPoint c))) := by
  obtain ⟨scan,probe⟩ := probe_replay c prefixRun .productZ scalar.pc scalar.live scalar.stack scalar.point image.beta
  let mid := execute Probe.productZ.code s
  have frame := product_marker_frame mid probe.live
  have pc : mid.rip = base + BitVec.ofNat 64 173 := by
    rw [probe.pc,scalar.pc]
    change base + 124#64 + 5#64 + 44#64 = base + 173#64
    bv_omega
  have scanPrefix := prefixRun.append scan
  obtain ⟨_,marks,_,seen⟩ := wrapper_replay (checked_markers adx).2.1 pc
    (c.image_after scanPrefix .wrapper) (c.code_rights .wrapper) (marker_data _ _).2.1 frame.2.1
  rw [seen] at marks
  have path := scan.append (lift_wrapper marks)
  have point : (productStage s).regs.get .rbx = c.cpu.regs.get .rdi :=
    (frame.2.2.2 .rbx (by decide)).trans ((probe.saved .rbx (by decide) (by decide)).trans scalar.point)
  have stack : (productStage s).regs.get .rsp = s.regs.get .rsp :=
    (frame.2.2.2 .rsp (by decide)).trans (probe.saved .rsp (by decide) (by decide))
  have z : fieldValue (byteView s.mem) (Probe.productZ.operand.value base s) =
      fromFp (multipliedPoint (initialPoint c)).z := by
    have v := congrArg (fun r : Nat × Nat × Nat => r.2.2) scalar.result
    unfold pointValue coordinates at v
    exact v
  have knownZero := probe_zero probe z
  have finite : (productStage s).getReg .b .r13 = boolWord (!(multipliedPoint (initialPoint c)).isInfinity) := by
    have observed := product_marker mid probe.live
    change (execute productMarkers mid).getReg .b .r13 = _
    rw [observed]
    change boolWord (!(mid.regs.get .rax == 0#64)) = _
    rw [knownZero]
    rfl
  refine ⟨path,?_,⟨frame.2.1,stack.trans scalar.stack,point,?_,?_,finite,scalar.savedArea.same_memory (frame.1.trans probe.memory)⟩,?_⟩
  · change (execute productMarkers mid).rip = _
    rw [frame.2.2.1,pc]
    change base + 173#64 + 7#64 = base + 180#64
    bv_omega
  · exact (frame.2.2.2 .rbp (by decide)).trans ((probe.saved .rbp (by decide) (by decide)).trans scalar.destination)
  · change Value.trunc .b ((productStage s).regs.get .r12) = _
    have preserved := (frame.2.2.2 .r12 (by decide)).trans (probe.saved .r12 (by decide) (by decide))
    exact (congrArg (Value.trunc .b) preserved).trans (scalar.inputInf.trans (input_mark_correct c))
  · have memory : (productStage s).mem = s.mem := frame.1.trans probe.memory
    apply initial_values
    · have accepted := c.input_after (prefixRun.append path)
      change readPoint (byteView (productStage s).mem) (c.cpu.regs.get .rdi) = _ at accepted
      rw [point,point_value,accepted,initialPoint,decode_coordinates _ c.canonicalPoint]
    · rw [memory,stack]
      exact scalar.result
    · have kept := c.literal_words (prefixRun.append path) image.beta (fun _ h => .inr (.inl h))
        (by change 48 ≤ 48; decide)
      change Crypto.BlsFpNeg.ARM64.readWords (byteView (productStage s).mem) (betaRegion base).base = _ at kept
      change (Crypto.BlsFpNeg.ARM64.readWords (byteView (productStage s).mem) (betaRegion base).base).value = _
      rw [kept]
      exact betaLoaded

theorem product_public {s t : Cpu} (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : productEvents s = productEvents t := by
  have a := Probe.productZ.effect s ls
  have b := Probe.productZ.effect t lt
  have pos : (execute Probe.productZ.code s).rip = (execute Probe.productZ.code t).rip := by rw [a.pc,b.pc,pc]
  unfold productEvents
  rw [Probe.productZ.public_events pc stack ls lt,(markers_public pos a.live b.live).2.1]

#print axioms input_mark_correct
#print axioms product_replay
#print axioms product_public

end Crypto.BlsG1InSubgroup.X86_64
