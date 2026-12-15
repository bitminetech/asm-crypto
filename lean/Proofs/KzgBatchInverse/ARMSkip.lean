import Proofs.KzgBatchInverse.ARMLookup

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.ARM64.Imported (addWithCarry64_add)

theorem clear_events (s : State) (w : WriteBlock s.mem (s.readReg64 .x24)) :
    decodedEvents skipZero s =
    [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
     ⟨s.pc+4#64,s.pc+8#64,s.sp,s.sp,[⟨true,s.readReg64 .x24,8⟩,⟨true,s.readReg64 .x24+8#64,8⟩]⟩,
     ⟨s.pc+8#64,s.pc+12#64,s.sp,s.sp,[⟨true,s.readReg64 .x24+16#64,8⟩,⟨true,s.readReg64 .x24+24#64,8⟩]⟩,
     ⟨s.pc+12#64,s.pc-56#64,s.sp,s.sp,[]⟩] := by
  obtain ⟨a,b,c,d⟩ := w
  rw [step_bytes.2.2]
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at a b c d
  simp (config := {decide := true}) [decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    execStp,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.writeSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.setMem,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,
    BitVec.sub_eq_add_neg,writeWords,a,b,c,d]

variable {c d : Context} {s t : State} {i : Nat}

theorem Cursor.skip_public (h : Cursor c i 256 s) (g : Cursor d i 256 t)
    (same : Public c d) (hi : i < c.req.count)
    (a : Addressed c i s) (z : Addressed d i t) :
    decodedEvents skipZero s = decodedEvents skipZero t ∧ (decodedEvents skipZero s).length ≤ 6 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have dst : s.readReg64 .x24 = t.readReg64 .x24 := by rw [a.output,z.output,same.req]
  have l := h.ready.writable (h.layout.output hi) (fun p hit => .inr (h.layout.valid.writes hi p hit))
  have j : i < d.req.count := by rw [← same.req];exact hi
  have r := g.ready.writable (g.layout.output j) (fun p hit => .inr (g.layout.valid.writes j p hit))
  rw [← a.output] at l
  rw [← z.output] at r
  rw [clear_events s l,clear_events t r,pc,dst,h.stack,g.stack,same.stack]
  exact ⟨rfl,by change 4 ≤ 6;decide⟩

theorem Cursor.skip (h : Cursor c i 256 s) (hi : i < c.req.count) (a : Addressed c i s) :
    c.Path s (decodedEvents skipZero s) (runDecoded skipZero s) ∧ Cursor c i 200 (runDecoded skipZero s) ∧
      Stored (slot c.req.dest i) (view s) (view (runDecoded skipZero s)) (encodeValue (0 : Fr)) := by
  have w := h.ready.writable (h.layout.output hi) (fun p hit => .inr (h.layout.valid.writes hi p hit))
  rw [← a.output] at w
  have eff := clear_output s w
  have path : c.Path s (decodedEvents skipZero s) (runDecoded skipZero s) :=
    segment fragments.skipZeroOK h.pc h.ready.code (by rw [eff];exact h.live)
  have mem : view (runDecoded skipZero s) = writeWords (view s) (slot c.req.dest i).base (fun _ => 0) 4 := by
    rw [eff,← a.output];rfl
  have store : Stored (slot c.req.dest i) (view s) (view (runDecoded skipZero s)) (encodeValue (0 : Fr)) := by
    rw [mem];exact stored_zero _ _ (h.layout.output hi).valid rfl
  refine ⟨path,⟨?_,h.active.output path (store.output h.layout.valid hi).2.2,?_⟩,store⟩
  · rw [eff];exact ⟨h.live,h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [eff];change s.pc - 56#64 = _;rw [h.pc];bv_omega

end Crypto.Kzg.BatchInverse.ARM64
