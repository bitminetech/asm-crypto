import Proofs.HKDFSHA256.ARM64ExpandConcurrency
import Proofs.HKDFSHA256.ARM64ExpandTraceFragments
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256.ARM64 (Addr enteredState rangeEvents range_agree_on frameMem
  frameEnterEvents save_code_events stack_mask routineAddress)

set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

private theorem ExpandFront.save_trace {base s b prk info length code} (c : ExpandFront base s b prk info length code) :
    rangeEvents expand 0 7 s = frameEnterEvents s.pc s.sp 192#64 := by
  have old : s.spAligned = true := by simp [Arm64.State.spAligned, stack_mask _ c.stackAligned]
  have writes (i : Fin 12) : s.mem.canWrite (s.sp - 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    c.local_write _ _ (by have := i.isLt; omega)
  simpa only [rangeEvents, expand_save_decoded, Option.getD_some] using
    save_code_events s 192#64 old (stack_mask _ c.local_alignment) writes

private theorem ExpandFront.arg_ptr {base s b prk info length code} (c : ExpandFront base s b prk info length code) :
    (enteredState s 192#64).readReg64 .x2 = b.length := by
  have same : (enteredState s 192#64).readReg64 .x2 = s.readReg64 .x2 := rfl
  exact same.trans c.lengthAddress.symm

private theorem ExpandFront.arg_read {base s b prk info length code} (c : ExpandFront base s b prk info length code) :
    let frame := enteredState s 192#64
    frame.mem.canRead (frame.readReg64 .x2) 8 = true := by
  dsimp only
  rw [c.arg_ptr]
  apply c.code_entry.entry_grants.read
  have h := caller_region_read s.mem b.lengthRegion c.valid.length c.lengthRead 0 8 (by change 8 ≤ 8; decide)
  simpa only [ExpandBuffers.lengthRegion, BitVec.add_zero] using h

private theorem capacity_next_agreement (check : CapacityCheck) {a b : Arm64.State}
    (pc : a.pc = b.pc)
    (capacity : a.mem.read64 (a.readReg64 check.pointer) = b.mem.read64 (b.readReg64 check.pointer))
    (count : a.readReg64 check.count = b.readReg64 check.count) :
    (capacityCounted check (capacityAvailable check a)).pc =
      (capacityCounted check (capacityAvailable check b)).pc := by
  let left := capacityAvailable check a
  let right := capacityAvailable check b
  have middlePC : left.pc = right.pc := by
    simp only [left, right, capacityAvailable, Arm64.State.setPC, pc, capacity]
  have room : left.readReg64 .x9 = right.readReg64 .x9 := by
    change a.mem.read64 (a.readReg64 check.pointer) - check.overhead.zeroExtend 64 =
      b.mem.read64 (b.readReg64 check.pointer) - check.overhead.zeroExtend 64
    rw [capacity]
  have kept (s : Arm64.State) : (capacityAvailable check s).readReg64 check.count = s.readReg64 check.count := by
    cases check <;> rfl
  have middleCount : left.readReg64 check.count = right.readReg64 check.count :=
    (kept a).trans (count.trans (kept b).symm)
  change (capacityCounted check left).pc = (capacityCounted check right).pc
  simp only [capacityCounted, Arm64.State.setPC, middlePC, room, middleCount]

structure ExpandFrontInvocation (base : Addr) where
  state : Arm64.State
  buffers : ExpandBuffers
  prk : ByteList
  info : ByteList
  length : Nat
  code : Addr → Prop
  caller : ExpandFront base state buffers prk info length code

theorem ExpandFrontInvocation.preflight_public {base : Addr} {a b : ExpandFrontInvocation base}
    (same : ExpandPublic a.buffers b.buffers a.prk a.info b.prk b.info a.length b.length ∧
      a.state.sp = b.state.sp ∧ a.state.readReg64 .lr = b.state.readReg64 .lr) :
    preflightEvents a.buffers a.state a.info a.length = preflightEvents b.buffers b.state b.info b.length := by
  obtain ⟨params, stack, link⟩ := same
  let fa := enteredState a.state 192#64
  let fb := enteredState b.state 192#64
  let xa := argumentState fa
  let xb := argumentState fb
  let ya := lengthChecked xa
  let yb := lengthChecked xb
  let ca := infoChecked ya
  let cb := infoChecked yb
  let oa := capacityCounted .scratch (capacityAvailable .scratch ca)
  let ob := capacityCounted .scratch (capacityAvailable .scratch cb)
  obtain ⟨ra, pa, pca, ma, spa, liveA⟩ := a.caller.arguments
  obtain ⟨rb, pb, pcb, mb, spb, liveB⟩ := b.caller.arguments
  have argsPC : xa.pc = xb.pc := pca.trans pcb.symm
  have argsSP : xa.sp = xb.sp := congrArg (· - 192#64) stack
  have initial : a.state.pc = b.state.pc := a.caller.pc.trans b.caller.pc.symm
  have save : rangeEvents expand 0 7 a.state = rangeEvents expand 0 7 b.state := by
    rw [a.caller.save_trace, b.caller.save_trace, initial, stack]
  have start : rangeEvents expand 0x1c 5 fa = rangeEvents expand 0x1c 5 fb :=
    (range_agree_on (before := [.x2]) (after := []) (by decide +kernel)
      (expand_arguments fa a.caller.arg_read) (expand_arguments fb b.caller.arg_read)
      liveA liveB (congrArg (· + 28#64) initial) argsSP
      (by
        intro r hit
        obtain rfl := List.mem_singleton.mp hit
        exact a.caller.arg_ptr.trans (params.lengthAddress.trans b.caller.arg_ptr.symm))).1
  have length : xa.readReg64 .x23 = xb.readReg64 .x23 := by
    rw [pa.length, pb.length, params.length]
  have lengthTrace := expand_length_trace argsPC argsSP length liveA liveB
  have checkedPC : ya.pc = yb.pc := by
    change xa.pc + (if 8160 < (xa.readReg64 .x23).toNat then 436#64 else 16#64) =
      xb.pc + (if 8160 < (xb.readReg64 .x23).toNat then 436#64 else 16#64)
    rw [argsPC, length]
  have checkedInfo : ya.readReg64 .x20 = yb.readReg64 .x20 := pa.info.trans (params.infoAddress.trans pb.info.symm)
  have infoMeta (c : ExpandFrontInvocation base) :
      16 + 8 ≤ c.buffers.info.bytes := by
    have head := c.caller.data.infoLayout.1
    have cap := c.caller.data.infoLayout.2.2.1
    have room := c.caller.data.infoFits
    omega
  have readInfo (c : ExpandFrontInvocation base) :
      let t := lengthChecked (argumentState (enteredState c.state 192#64))
      t.mem.canRead (t.readReg64 .x20 + 16#64) 8 = true := by
    let t := lengthChecked (argumentState (enteredState c.state 192#64))
    have p : t.readReg64 .x20 = c.buffers.info.base := c.caller.arguments.2.1.info
    change t.mem.canRead (t.readReg64 .x20 + 16#64) 8 = true
    rw [p]
    exact c.caller.code_entry.entry_grants.read _ _
      (caller_region_read _ c.buffers.info c.caller.valid.info c.caller.infoRead 16 8 (infoMeta c))
  have checkedSp : ya.sp = yb.sp := argsSP
  have countTrace := (range_agree_on (before := [.x20]) (after := []) (by decide +kernel)
    (expand_read_info_count ya (readInfo a)) (expand_read_info_count yb (readInfo b))
    liveA liveB checkedPC checkedSp (by
      intro r hit
      obtain rfl := List.mem_singleton.mp hit
      exact checkedInfo)).1
  have scratchCount (c : ExpandFrontInvocation base) :
      let t := infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))
      t.readReg64 .x25 = BitVec.ofNat 64 c.info.bytes.size := by
    let t := infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))
    have param := c.caller.arguments.2.1
    change (frameMem c.state 192#64).read64 ((argumentState (enteredState c.state 192#64)).readReg64 .x20 + 16#64) = _
    rw [param.info]
    exact (c.caller.word_preserved c.buffers.info c.caller.valid.info
      c.caller.valid.stackInput.2.1 16 (infoMeta c)).trans c.caller.data.infoBytes.count
  have scratchValue (c : ExpandFrontInvocation base) :
      let t := infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))
      t.mem.read64 (t.readReg64 .x21) = BitVec.ofNat 64 c.buffers.scratch.bytes := by
    let t := infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))
    have p : t.readReg64 .x21 = c.buffers.scratch.base := c.caller.arguments.2.1.scratch
    change t.mem.read64 (t.readReg64 .x21) = _
    rw [p]
    have same := c.caller.word_preserved c.buffers.scratch c.caller.valid.scratch
      c.caller.valid.stackScratch 0 c.caller.data.scratchMin
    change (frameMem c.state 192#64).read64 (c.buffers.scratch.base + 0#64) =
      c.state.mem.read64 (c.buffers.scratch.base + 0#64) at same
    simpa only [BitVec.add_zero, c.caller.data.scratchBytes] using same
  have scratchRead (c : ExpandFrontInvocation base) :
      let t := infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))
      t.mem.canRead (t.readReg64 .x21) 8 = true := by
    let t := infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))
    have p : t.readReg64 .x21 = c.buffers.scratch.base := c.caller.arguments.2.1.scratch
    change t.mem.canRead (t.readReg64 .x21) 8 = true
    rw [p]
    have allowed := caller_region_read _ c.buffers.scratch c.caller.valid.scratch c.caller.scratchRead 0 8
      c.caller.data.scratchMin
    exact c.caller.code_entry.entry_grants.read _ _ (by simpa only [BitVec.add_zero] using allowed)
  have capPC : ca.pc = cb.pc := congrArg (· + 8#64) checkedPC
  have capSP : ca.sp = cb.sp := argsSP
  have ptrEqual : ca.readReg64 .x21 = cb.readReg64 .x21 :=
    pa.scratch.trans (params.scratchAddress.trans pb.scratch.symm)
  have capEqual : ca.mem.read64 (ca.readReg64 .x21) = cb.mem.read64 (cb.readReg64 .x21) :=
    (scratchValue a).trans ((congrArg (BitVec.ofNat 64) params.scratchCapacity).trans (scratchValue b).symm)
  have countEqual : ca.readReg64 .x25 = cb.readReg64 .x25 :=
    (scratchCount a).trans ((congrArg (BitVec.ofNat 64) params.infoCount).trans (scratchCount b).symm)
  have scratchTrace := expand_capacities_trace .scratch capPC capSP ptrEqual capEqual countEqual
    liveA liveB (scratchRead a) (scratchRead b)
  have outPC : oa.pc = ob.pc := capacity_next_agreement .scratch capPC capEqual countEqual
  have outSP : oa.sp = ob.sp := argsSP
  have outEqual : oa.readReg64 .x22 = ob.readReg64 .x22 :=
    pa.output.trans (params.outputAddress.trans pb.output.symm)
  have outValue (c : ExpandFrontInvocation base) :
      let t := capacityCounted .scratch (capacityAvailable .scratch
        (infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))))
      t.mem.read64 (t.readReg64 .x22) = BitVec.ofNat 64 c.buffers.output.bytes := by
    let t := capacityCounted .scratch (capacityAvailable .scratch
      (infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))))
    have p : t.readReg64 .x22 = c.buffers.output.base := c.caller.arguments.2.1.output
    change t.mem.read64 (t.readReg64 .x22) = _
    rw [p]
    have same := c.caller.word_preserved c.buffers.output c.caller.valid.output
      c.caller.valid.stackOutput 0 c.caller.data.outputMin
    change (frameMem c.state 192#64).read64 (c.buffers.output.base + 0#64) =
      c.state.mem.read64 (c.buffers.output.base + 0#64) at same
    simpa only [BitVec.add_zero, c.caller.data.outputBytes] using same
  have outRead (c : ExpandFrontInvocation base) :
      let t := capacityCounted .scratch (capacityAvailable .scratch
        (infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))))
      t.mem.canRead (t.readReg64 .x22) 8 = true := by
    let t := capacityCounted .scratch (capacityAvailable .scratch
      (infoChecked (lengthChecked (argumentState (enteredState c.state 192#64)))))
    have p : t.readReg64 .x22 = c.buffers.output.base := c.caller.arguments.2.1.output
    change t.mem.canRead (t.readReg64 .x22) 8 = true
    rw [p]
    exact c.caller.code_entry.entry_grants.read _ _ c.caller.outputHeaderRead
  have outCap : oa.mem.read64 (oa.readReg64 .x22) = ob.mem.read64 (ob.readReg64 .x22) :=
    (outValue a).trans ((congrArg (BitVec.ofNat 64) params.outputCapacity).trans (outValue b).symm)
  have outCount : oa.readReg64 .x23 = ob.readReg64 .x23 := length
  have outputTrace := expand_capacities_trace .output outPC outSP outEqual outCap outCount
    liveA liveB (outRead a) (outRead b)
  have sameScratch : hkdfExpandScratchRequired a.info = hkdfExpandScratchRequired b.info := by
    simp only [hkdfExpandScratchRequired, params.infoCount]
  change ((rangeEvents expand 0 7 a.state ++ rangeEvents expand 0x1c 5 fa) ++ rangeEvents expand 0x30 4 xa) ++
    (if hkdfMaxLength < a.length then [] else (rangeEvents expand 0x40 2 ya ++ capacityEvents .scratch ca) ++
      (if a.buffers.scratch.bytes < hkdfExpandScratchRequired a.info then [] else capacityEvents .output oa)) = _
  rw [save, start, lengthTrace, params.length, countTrace, scratchTrace, params.scratchCapacity, sameScratch, outputTrace]
  rfl

theorem ExpandInvocation.preflight_public {base : Addr} {a b : ExpandInvocation base}
    (same : a.Public b) :
    preflightEvents a.buffers a.state a.info a.length = preflightEvents b.buffers b.state b.info b.length :=
  ExpandFrontInvocation.preflight_public (a := ⟨a.state, a.buffers, a.prk, a.info, a.length, _, a.caller.front⟩)
    (b := ⟨b.state, b.buffers, b.prk, b.info, b.length, _, b.caller.front⟩) same

end Crypto.HKDFSHA256.ARM64
