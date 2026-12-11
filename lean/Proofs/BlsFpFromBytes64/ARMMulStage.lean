import Proofs.BlsFpFromBytes64.ARMMulOperands

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (FieldWrite)
open Crypto.Poly1305.ARM64 (Replay fragment_replay)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_perm writeWords_canRead)

def mulResultState (i : MulSite) (s : State) : State :=
  runDecoded Crypto.BlsFpMul.ARM64.stagedCode (entered i.stage s)

def MulSite.factor : MulSite → Nat
  | .low => radixSquared
  | .high => radixCubed

structure MulFinished {base : Word} (c : Invocation base) (i : MulSite) (s t : State) : Prop where
  value : (readWords t.mem (i.target c.cpu).base).value =
    Crypto.BlsFpMul.referenceValue (readWords s.mem (i.left c.cpu).base).value i.factor
  memory : ∀ p, ¬(i.target c.cpu).Contains p → ¬(mulStack c.cpu).Contains p → t.mem.cells p = s.mem.cells p
  pointers : Pointers c.cpu t
  pc : t.pc = base + BitVec.ofNat 64 (i.stage.callOffset + 4)
  live : t.status = .Running
  context : Context c.cpu t

def MulTrace (base : Word) (i : MulSite) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ front child, DispatchTrace base i.stage s front ∧
    Replay (imageAt base .mul) (entered i.stage s) BlsFpMul.ARM64.stagedCode child (mulResultState i s) ∧
    events = front ++ child

theorem MulEntry.frame {base : Word} {c : Invocation base} {i : MulSite} {s t : State}
    (facts : MulEntry i base c.cpu s t) :
    Crypto.BlsFpMul.ARM64.frameAddress t = (mulStack c.cpu).base := by
  rw [Crypto.BlsFpMul.ARM64.frameAddress, facts.stack, low_address, mul_stack_base, BitVec.sub_sub]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem run_multiply {base : Word} (c : Invocation base) (i : MulSite) (s : State)
    (ptrs : Pointers c.cpu s) (pc : s.pc = base + i.stage.offset) (live : s.status = .Running)
    (ctx : Context c.cpu s) (loaded : ∀ im, (imageAt base im).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (mulResultState i s) ∧
      MulFinished c i s (mulResultState i s) ∧ MulTrace base i s events := by
  let entry := entered i.stage s
  let out := mulResultState i s
  have facts := mul_entry i ptrs pc live
  have inContext : Context c.cpu entry := by
    constructor
    · intro p; rw [facts.memory]; exact ctx.perm p
    · intro p n grant; rw [facts.memory]; exact ctx.readable p n grant
    · intro p a b; rw [facts.memory]; exact ctx.cells p a b
  have operands := mul_operands i c facts inContext
  obtain ⟨words, numeric, mem, returned, stack, status, _, backedDst, backedSrc, _, _⟩ :=
    Crypto.BlsFpMul.ARM64.staged_serial entry operands
  change out.mem = _ at mem
  have outLive := status.trans facts.live
  obtain ⟨_, dispatch, beforeTrace⟩ := stage_dispatch i.stage pc live (loaded .wrapper)
  have atEntry := dispatch.keeps_code (loaded .mul)
  obtain ⟨_, called⟩ := fragment_replay Crypto.BlsFpMul.ARM64.StandardCall.image_decodes
    (by simpa using facts.pc) atEntry outLive
  have body := replay_linked (imageAt := imageAt base) (routine := Image.mul) called Crypto.BlsFpMul.ARM64.StandardCall.allowedCode
  have targetMem : FieldWrite (Crypto.BlsFpMul.ARM64.frameMemory entry) out.mem (i.target c.cpu).base words := by
    rw [mem, facts.result]
    exact FieldWrite.of_store _ _ _ (mul_target_valid c i)
  have preserves (p : Word) (outsideTarget : ¬(i.target c.cpu).Contains p)
      (outsideSpill : ¬(mulStack c.cpu).Contains p) : out.mem.cells p = s.mem.cells p := by
    have spill : 8 * 4 ≤ (p - (mulStack c.cpu).base).toNat :=
      caller_outside_delta _ (mul_stack_valid c) p outsideSpill
    rw [targetMem.outside p outsideTarget, Crypto.BlsFpMul.ARM64.frameMemory]
    change (Crypto.HMACSHA256.ARM64.writeWords entry.mem (Crypto.BlsFpMul.ARM64.frameAddress entry)
      (Crypto.BlsFpMul.ARM64.saveWord entry) 4).cells p = _
    rw [facts.frame (c := c)]
    exact (writeWords_outside _ _ _ 4 _ spill).trans (congrArg (fun m : Arm64.Memory => m.cells p) facts.memory)
  have preservesContext : Context c.cpu out := by
    constructor
    · intro p
      rw [mem, Crypto.BlsFpNeg.ARM64.writeWords, writeWords_perm, Crypto.BlsFpMul.ARM64.frameMemory, writeWords_perm]
      exact inContext.perm p
    · intro p n grant
      rw [mem, Crypto.BlsFpNeg.ARM64.writeWords, Crypto.BlsFpMul.ARM64.frameMemory]
      exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ (inContext.readable p n grant))
    · intro p outsideOut outsideStack
      exact (preserves p (fun h => outsideStack (mul_target_inside c i p h))
        (fun h => outsideStack (mul_stack_inside c p h))).trans (ctx.cells p outsideOut outsideStack)
  have valRight : (readWords entry.mem (tableRegion base i.table).base).value = i.factor := by
    have size : 48 ≤ (tableRegion base i.table).bytes := by cases i <;> change 48 ≤ 48 <;> decide
    rw [inContext.table_words c i.table size]
    cases i
    · exact c.squaredValue
    · exact c.cubedValue
  have numeric' :
      words.value = Crypto.BlsFpMul.referenceValue (readWords s.mem (i.left c.cpu).base).value i.factor := by
    change words.value = Crypto.BlsFpMul.referenceValue
      (readWords entry.mem (entry.readReg64 .x0)).value (readWords entry.mem (entry.readReg64 .x1)).value at numeric
    rw [facts.left, facts.right, valRight, facts.memory] at numeric
    exact numeric
  exact ⟨_, dispatch.append body, ⟨(congrArg Crypto.BlsFpNeg.Words.value targetMem.result).trans numeric',
    preserves, ⟨backedSrc.trans facts.src, backedDst.trans facts.dst, stack.trans facts.stack⟩,
    returned.trans facts.returns, outLive, preservesContext⟩, ⟨_, _, beforeTrace, called, rfl⟩⟩

end Crypto.BlsFpFromBytes64.ARM64
