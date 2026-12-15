import Proofs.KzgBatchInverse.ARMScan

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




variable {c d : Context} {s t : State} {i : Nat} {value : Nat}

open Crypto.ChaCha20.ARM64 (execute)

structure TestState (s t : State) (delta : Address) : Prop where
  status : t.status = s.status
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  input : t.readReg64 .x20 = s.readReg64 .x20
  count : t.readReg64 .x21 = s.readReg64 .x21
  index : t.readReg64 .x22 = s.readReg64 .x22
  source : t.readReg64 .x23 = s.readReg64 .x23
  dest : t.readReg64 .x24 = s.readReg64 .x24
  pc : t.pc = s.pc + delta

theorem test_tail (s : State) (delta : Address) :
    TestState s ((execute compare s).setPC ((execute compare s).pc + delta)) (4#64 + delta) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,BitVec.add_assoc _ _ _⟩

theorem ScanFacts.branch (k : ScanFacts s) (delta : Address) :
    TestState s ((tested s).setPC ((tested s).pc + delta)) (32#64 + (4#64 + delta)) := by
  have a := test_tail (scanned s) delta
  exact ⟨a.status.trans k.status,a.memory.trans k.memory,a.stack.trans k.stack,a.output.trans k.output,
    a.input.trans k.input,a.count.trans k.count,a.index.trans k.index,a.source.trans k.source,a.dest.trans k.dest,
    a.pc.trans ((congrArg (· + (4#64 + delta)) k.pc).trans (BitVec.add_assoc _ _ _))⟩

theorem testForward_facts (s : State) (acc : Crypto.P256.ModAdd.ARM64.ReadBlock s.mem (s.readReg64 .x23)) :
    TestState s (runDecoded testForward s)
      (32#64 + (4#64 + if residue s.mem (s.readReg64 .x23) = 0 then 36#64 else 4#64)) := by
  rw [(test_effect s acc).1]
  exact (scan_effect s acc).branch _

theorem testBack_facts (s : State) (acc : Crypto.P256.ModAdd.ARM64.ReadBlock s.mem (s.readReg64 .x23)) :
    TestState s (runDecoded testBack s)
      (32#64 + (4#64 + if residue s.mem (s.readReg64 .x23) = 0 then 4#64 else 20#64)) := by
  rw [(test_effect s acc).2]
  exact (scan_effect s acc).branch _

theorem Cursor.branchFront_public (h : Cursor c i 108 s) (g : Cursor d i 108 t)
    (same : Public c d) (hi : i < c.req.count)
    (ptr : s.readReg64 .x23 = (slot c.req.source i).base)
    (ptr' : t.readReg64 .x23 = (slot d.req.source i).base)
    (left : residue (view s) (slot c.req.source i).base = value)
    (right : residue (view t) (slot d.req.source i).base = value) :
    decodedEvents testForward s = decodedEvents testForward t ∧ (decodedEvents testForward s).length ≤ 10 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have eq : s.readReg64 .x23 = t.readReg64 .x23 := by rw [ptr,ptr',same.req]
  apply frontTest_public s t pc (by rw [h.stack,g.stack,same.stack]) eq
  · rw [ptr];exact h.ready.readable (h.layout.source hi)
  · rw [ptr'];exact g.ready.readable (g.layout.source (by rw [← same.req];exact hi))
  · rw [ptr,ptr'];exact left.trans right.symm

theorem Cursor.branchFront (h : Cursor c i 108 s) (hi : i < c.req.count)
    (ptr : s.readReg64 .x23 = (slot c.req.source i).base)

    (val : residue (view s) (slot c.req.source i).base = value) :
    Passed c i (if value = 0 then 180 else 148) s (runDecoded testForward s) (decodedEvents testForward s) ∧
      Pointers c i .forward (runDecoded testForward s) := by
  have acc := h.ready.readable (h.layout.source hi)
  rw [← ptr] at acc val
  have k := testForward_facts s acc
  have path : c.Path s (decodedEvents testForward s) (runDecoded testForward s) :=
    segment scanStart_checked h.pc h.ready.code (k.status.trans h.live)
  have mem : view (runDecoded testForward s) = view s := k.memory
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,?_⟩
  · exact ⟨k.status.trans h.live,k.stack.trans h.stack,k.output.trans h.dest,k.input.trans h.source,
      k.count.trans h.count,k.index.trans h.index⟩
  · change residue s.mem (s.readReg64 .x23) = value at val
    rw [k.pc,val,h.pc]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  · exact ⟨k.source.trans ptr,fun h => (h rfl).elim⟩

theorem Cursor.branchBack_public (h : Cursor c i 216 s) (g : Cursor d i 216 t)
    (same : Public c d) (hi : i < c.req.count)
    (ptr : s.readReg64 .x23 = (slot c.req.source i).base)
    (ptr' : t.readReg64 .x23 = (slot d.req.source i).base)
    (left : residue (view s) (slot c.req.source i).base = value)
    (right : residue (view t) (slot d.req.source i).base = value) :
    decodedEvents testBack s = decodedEvents testBack t ∧ (decodedEvents testBack s).length ≤ 10 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have eq : s.readReg64 .x23 = t.readReg64 .x23 := by rw [ptr,ptr',same.req]
  apply backTest_public s t pc (by rw [h.stack,g.stack,same.stack]) eq
  · rw [ptr];exact h.ready.readable (h.layout.source hi)
  · rw [ptr'];exact g.ready.readable (g.layout.source (by rw [← same.req];exact hi))
  · rw [ptr,ptr'];exact left.trans right.symm

theorem Cursor.branchBack (h : Cursor c i 216 s) (hi : i < c.req.count)
    (ptr : s.readReg64 .x23 = (slot c.req.source i).base)
    (dst : s.readReg64 .x24 = (slot c.req.dest i).base)
    (val : residue (view s) (slot c.req.source i).base = value) :
    Passed c i (if value = 0 then 256 else 272) s (runDecoded testBack s) (decodedEvents testBack s) ∧
      Addressed c i (runDecoded testBack s) := by
  have acc := h.ready.readable (h.layout.source hi)
  rw [← ptr] at acc val
  have k := testBack_facts s acc
  have path : c.Path s (decodedEvents testBack s) (runDecoded testBack s) :=
    segment scanEnd_checked h.pc h.ready.code (k.status.trans h.live)
  have mem : view (runDecoded testBack s) = view s := k.memory
  refine ⟨⟨path,⟨?_,h.active.same path mem,?_⟩,mem⟩,?_⟩
  · exact ⟨k.status.trans h.live,k.stack.trans h.stack,k.output.trans h.dest,k.input.trans h.source,
      k.count.trans h.count,k.index.trans h.index⟩
  · change residue s.mem (s.readReg64 .x23) = value at val
    rw [k.pc,val,h.pc]
    split <;> simp only [BitVec.add_assoc] <;> rfl
  · exact ⟨k.source.trans ptr,k.dest.trans dst⟩

end Crypto.Kzg.BatchInverse.ARM64
