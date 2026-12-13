import Proofs.HMACSHA256.ARM64FinishCallState
import Proofs.HMACSHA256.ARM64FinishSHAResources

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference FinishProfile
open KeyProfile (System)
open Crypto.ARM64.CallFrame (State)
open Crypto.Baseline (Authority)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

structure ProfileFinishBody (fast : Bool) (os : System) (base : Addr) (s : State)
    (out : State) (inner : ByteList) (key : HmacKeyBlock) where
  afterInner : State
  header : Arm64.State
  mask : Arm64.State
  outerList : Arm64.State
  extent : Nat
  authority : Authority
  innerTrace : List InstructionObservation
  outerTrace : List InstructionObservation
  innerEntry : FinishSHAEntry fast (armSHATarget os fast base) (profileInnerCall os fast base s.cpu) inner extent authority
  innerRun : FinishSHAExecution fast (armSHATarget os fast base)
    ⟨profileInnerCall os fast base s.cpu, s.fpcr⟩ afterInner inner innerTrace
  innerResult : FinishSHAResult fast ⟨profileInnerCall os fast base s.cpu, s.fpcr⟩ afterInner inner
  innerReturn : afterInner.cpu.pc = base + 0x2c#64
  innerSP : afterInner.cpu.sp = s.cpu.sp
  innerKey : afterInner.cpu.readReg64 .x19 = s.cpu.readReg64 .x1
  writeHeader : runRange finish 0x2c 6 afterInner.cpu = some header
  preparePad : runRange finish 0x44 4 header = some mask
  writePad : runRange finish 0x54 16 mask = some outerList
  outerPC : outerList.pc = base + 0x94#64
  outerSP : outerList.sp = s.cpu.sp
  outerMac : outerList.readReg64 .x20 = s.cpu.readReg64 .x2
  outerEntry : FinishSHAEntry fast (armSHATarget os fast base) (profileOuterCall os fast base outerList)
    (hmacOuter key (sha256 inner).2) 120 authority
  outerRun : FinishSHAExecution fast (armSHATarget os fast base)
    ⟨profileOuterCall os fast base outerList, afterInner.fpcr⟩ out (hmacOuter key (sha256 inner).2) outerTrace
  outerResult : FinishSHAResult fast ⟨profileOuterCall os fast base outerList, afterInner.fpcr⟩ out
    (hmacOuter key (sha256 inner).2)
  outerReturn : out.cpu.pc = base + 0xa0#64
  sp : out.cpu.sp = s.cpu.sp
  digest : memoryBytes32 out.cpu.mem (s.cpu.readReg64 .x2) = (hmacFinish inner key).map UInt8.toBitVec
  frame : ∀ p, finishSHALower fast ≤ (p - finishSHAStart fast s.cpu).toNat →
    24 ≤ (p - (s.cpu.sp + 96#64)).toNat → 64 ≤ (p - (s.cpu.sp + 120#64)).toNat →
    32 ≤ (p - (s.cpu.sp + 184#64)).toNat → 32 ≤ (p - s.cpu.readReg64 .x2).toNat →
    out.cpu.mem.cells p = s.cpu.mem.cells p

theorem profile_finish_body (fast : Bool) (os : System) (base : Addr) (start : State)
    (inner : ByteList) (key : HmacKeyBlock) (extent : Nat) (authority : Authority)
    (pc : start.cpu.pc = base + 0x1c#64)
    (length : inner.bytes.size < 2^61)
    (innerReady : FinishSHAEntry fast (armSHATarget os fast base) (profileInnerCall os fast base start.cpu) inner extent authority)
    (align : start.cpu.spAligned = true)
    (keyAt : ∀ i : Fin 64, start.cpu.mem.read8 (start.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val) = key[i.val].toBitVec)
    (keyOffInnerStack : ∀ i : Fin 64, finishSHALower fast ≤
      (start.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val - finishSHAStart fast start.cpu).toNat)
    (keyOffInnerOutput : ∀ i : Fin 64, 32 ≤
      (start.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val - (start.cpu.sp + 184#64)).toNat)
    (keyOffHeader : ∀ i : Fin 64, 24 ≤
      (start.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val - (start.cpu.sp + 96#64)).toNat)
    (keyOffPad : ∀ i : Fin 64, 64 ≤
      (start.cpu.readReg64 .x1 + BitVec.ofNat 64 i.val - (start.cpu.sp + 120#64)).toNat)
    (writeRead : ∀ mid : State,
      FinishSHAResult fast ⟨profileInnerCall os fast base start.cpu, start.fpcr⟩ mid inner →
      (∀ i : Fin 3, mid.cpu.mem.canWrite (mid.cpu.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) ∧
      (∀ i : Fin 8, mid.cpu.mem.canWrite (mid.cpu.sp + 120#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) ∧
      (∀ i : Fin 8, mid.cpu.mem.canRead (mid.cpu.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true))
    (outerResources : ∀ (mid : State) observations header mask outer,
      FinishSHAExecution fast (armSHATarget os fast base)
        ⟨profileInnerCall os fast base start.cpu, start.fpcr⟩ mid inner observations →
      FinishSHAResult fast ⟨profileInnerCall os fast base start.cpu, start.fpcr⟩ mid inner →
      runRange finish 0x2c 6 mid.cpu = some header →
      runRange finish 0x44 4 header = some mask →
      runRange finish 0x54 16 mask = some outer →
      outer.sp = start.cpu.sp → outer.readReg64 .x20 = start.cpu.readReg64 .x2 →
      FinishSHAResources fast (armSHATarget os fast base) (profileOuterCall os fast base outer) 120 authority) :
    ∃ out, ∃ body : ProfileFinishBody fast os base start out inner key,
      body.extent = extent ∧ body.authority = authority := by
  let s := start.cpu
  obtain ⟨_, arg, keyReg, macReg, _, sp, mem⟩ := inner_call_registers s
  obtain ⟨midFrame, observations, innerRun, hashed⟩ :=
    finish_sha_run fast (s := ⟨profileInnerCall os fast base s, start.fpcr⟩) innerReady
  let mid := midFrame.cpu
  have link : (profileInnerCall os fast base s).readReg64 .lr = base + 0x2c#64 := by
    rw [show (profileInnerCall os fast base s).readReg64 .lr = (innerCallState s).readReg64 .lr from rfl,
      (inner_call_registers s).2.2.2.2.1, pc, BitVec.add_assoc]
    rfl
  have midPC := hashed.link.trans link
  have midSP := hashed.sp.trans sp
  have nvKey : mid.readReg64 .x19 = (profileInnerCall os fast base s).readReg64 .x19 :=
    congrFun hashed.saved ⟨1, by decide⟩
  have nvMac : mid.readReg64 .x20 = (profileInnerCall os fast base s).readReg64 .x20 :=
    congrFun hashed.saved ⟨2, by decide⟩
  have midKey := nvKey.trans keyReg
  have midMac := nvMac.trans macReg
  have midAligned : mid.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [midSP]
    exact align
  have keyBytes (i : Fin 64) :
      mid.mem.read8 (mid.readReg64 .x19 + BitVec.ofNat 64 i.val) = key[i.val].toBitVec := by
    rw [midKey]
    have kept := hashed.frame _ (show finishSHALower fast ≤
      (s.readReg64 .x1 + BitVec.ofNat 64 i.val - finishSHAStart fast s).toNat from keyOffInnerStack i)
      (by change 32 ≤ (_ - (innerCallState s).readReg64 .x1).toNat; rw [arg]; exact keyOffInnerOutput i)
    change mid.mem.cells _ = (innerCallState s).mem.cells _ at kept
    rw [mem] at kept
    exact (read8_of_cell _ kept).trans (keyAt i)
  have innerBytes (i : Fin 32) :
      mid.mem.read8 (mid.sp + 184#64 + BitVec.ofNat 64 i.val) = (sha256 inner).2[i.val].toBitVec := by
    rw [midSP, ← arg]
    have byte := congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) hashed.digest
    simpa only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] using byte
  obtain ⟨headerWrite, padWrite, keyRead⟩ := writeRead midFrame hashed
  obtain ⟨header, mask, list, headerRun, maskRun, listRun, listSP, listStatus, listPC, listMac, encoding, localFrame⟩ :=
    finish_outer_list mid key (sha256 inner).2 midAligned headerWrite padWrite keyRead
      (by rw [midSP, midKey]; exact keyOffHeader) (by rw [midSP, midKey]; exact keyOffPad) keyBytes innerBytes
  have reached : list.pc = base + 0x94#64 := by
    rw [listPC, midPC, BitVec.add_assoc]
    rfl
  obtain ⟨input, output, _, stack, listMem⟩ := outer_call_registers list
  let outer := hmacOuter key (sha256 inner).2
  have entry : FinishSHAEntry fast (armSHATarget os fast base) (profileOuterCall os fast base list) outer 120 authority :=
    finish_sha_entry (outerResources midFrame observations header mask list innerRun hashed headerRun maskRun listRun
      (listSP.trans midSP) (listMac.trans midMac)) (hmacOuter_layout key (sha256 inner).2)
      (by change 120 ≤ 120; decide) (by change 120 < 2^64; decide) (by rw [hmacOuter_length]; decide)
      (by change EncodedByteList (outerCallState list).mem ((outerCallState list).readReg64 .x0) outer;
          rw [input, listMem, listSP]; exact encoding) rfl (listStatus.trans hashed.live)
  obtain ⟨out, outerTrace, outerRun, final⟩ :=
    finish_sha_run fast (s := ⟨profileOuterCall os fast base list, midFrame.fpcr⟩) entry
  have outerLink : (profileOuterCall os fast base list).readReg64 .lr = base + 0xa0#64 := by
    change (outerCallState list).readReg64 .lr = _
    rw [(outer_call_registers list).2.2.1, reached, BitVec.add_assoc]
    rfl
  refine ⟨out, ⟨midFrame, header, mask, list, extent, authority, observations, outerTrace, innerReady,
    innerRun, hashed, midPC, midSP, midKey, headerRun, maskRun, listRun, reached,
    listSP.trans midSP, listMac.trans midMac, entry, outerRun, final, final.link.trans outerLink,
    (final.sp.trans stack).trans (listSP.trans midSP), ?_, ?_⟩, rfl, rfl⟩
  · rw [hmacFinish_calls inner key length, ← midMac, ← listMac, ← output]
    exact final.digest
  · intro p offStack offHead offPad offInner offMAC
    have stackSame : finishSHAStart fast (profileOuterCall os fast base list) = finishSHAStart fast s := by
      unfold finishSHAStart
      rw [show (profileOuterCall os fast base list).sp = list.sp from stack, listSP, midSP]
    have firstStack : finishSHAStart fast (profileInnerCall os fast base s) = finishSHAStart fast s :=
      congrArg (fun stack => stack - BitVec.ofNat 64 (finishSHALower fast)) sp
    have resultAddress : (profileOuterCall os fast base list).readReg64 .x1 = s.readReg64 .x2 :=
      output.trans (listMac.trans midMac)
    calc
      out.cpu.mem.cells p = (profileOuterCall os fast base list).mem.cells p :=
        final.frame p (by rw [stackSame]; exact offStack) (by rw [resultAddress]; exact offMAC)
      _ = list.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) listMem
      _ = mid.mem.cells p := localFrame p (by rw [midSP]; exact offHead) (by rw [midSP]; exact offPad)
      _ = (profileInnerCall os fast base s).mem.cells p :=
        hashed.frame p (by rw [firstStack]; exact offStack) (by
          change 32 ≤ (p - (innerCallState s).readReg64 .x1).toNat
          rw [arg]; exact offInner)
      _ = s.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) mem

end Crypto.HMACSHA256.ARM64
