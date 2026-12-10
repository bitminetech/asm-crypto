import Proofs.BlsG1Uncompress.ARMMulAdmission
import Proofs.BlsFpMul.ARMStandardFacts
import Proofs.BlsG1Uncompress.ARMMulPair

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp12Mul.ARM64 (restore_linked_path view_mem view_reg)
open Crypto.BlsG2Compress.ARM64 (field_words_view)
open Crypto.BlsFpMul.ARM64 (tableInput stagedCode)
open Crypto.BlsFpMul.ARM64.StandardCall (allowedCode pathOfRun reference_bytes serialFacts)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

attribute [local irreducible] Crypto.BlsFpMul.ARM64.StandardCall.run

local notation "MulInvocation" => Crypto.BlsFpMul.ARM64.StandardCall.Invocation
local notation "mulScope" => Crypto.BlsFpMul.ARM64.StandardCall.mulScope
local notation "mulField" => Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion
local notation "mulFrame" => Crypto.BlsFpMul.ARM64.StandardCall.stackRegion

structure ProductPhysical (base : Address) (entry out : State) : Prop where
  output : (readWords out.mem (entry.readReg64 .x2)).bytes =
    BlsFpMul.referenceBytes (readWords entry.mem (entry.readReg64 .x0)).bytes
      (readWords entry.mem (entry.readReg64 .x1)).bytes
  returns : out.pc = entry.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = entry.sp
  saved : ∀ r : Fin 31, 18 ≤ r.val →
    out.readReg64 (.gpr (BitVec.ofNat 5 r.val)) = entry.readReg64 (.gpr (BitVec.ofNat 5 r.val))
  frame : ∀ p, ¬(mulScope (mulAt base) entry).exclusive p → out.mem.cells p = entry.mem.cells p

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4100000 in
theorem product_lift {base : Address} (entry : State) (p : MulInvocation (mulAt base))
    (cpu : p.cpu = productView base entry) (result : Crypto.BlsFpNeg.Words)
    (facts : Crypto.BlsFpMul.ARM64.StandardCall.SerialFacts p (Crypto.BlsFpMul.ARM64.StandardCall.run p.cpu) result)
    {trace : List InstructionObservation}
    (walk : Crypto.Poly1305.ARM64.Replay (Crypto.BlsFpMul.ARM64.StandardPublic.program (mulAt base)) p.cpu
      stagedCode trace (Crypto.BlsFpMul.ARM64.StandardCall.run p.cpu)) :
    ∃ out, LinkedExecution (imageAt base) entry trace out ∧ ProductPhysical base entry out := by
  have serial := replay_linked (imageAt := imageAt base) (routine := Image.multiply) walk allowedCode
  obtain ⟨out, actual, viewOut, unchanged⟩ := restore_linked_path serial entry cpu
  have keptReg (r : Arm64.Reg) : p.cpu.readReg64 r = entry.readReg64 r := by rw [cpu, productView, view_reg]
  have outReg (r : Arm64.Reg) : (Crypto.BlsFpMul.ARM64.StandardCall.run p.cpu).readReg64 r = out.readReg64 r := by
    rw [viewOut, view_reg]
  have stackInView : p.cpu.sp = (productView base entry).sp := congrArg State.sp cpu
  refine ⟨out, actual, ⟨?_, ?_, ?_, ?_, ?_, unchanged⟩⟩
  · have words := Crypto.BlsFpMul.ARM64.StandardCall.result_words p result (fun _ _ => rfl) facts.memory
    have val := reference_bytes result _ _ facts.value
    have field : (tableInput (Crypto.BlsFpMul.ARM64.StandardCall.run p.cpu).mem (p.cpu.readReg64 .x2)).bytes =
        BlsFpMul.referenceBytes (tableInput p.cpu.mem (p.cpu.readReg64 .x0)).bytes
          (tableInput p.cpu.mem (p.cpu.readReg64 .x1)).bytes := by
      change (tableInput (Crypto.BlsFpMul.ARM64.StandardCall.run p.cpu).mem (Crypto.BlsFpMul.ARM64.StandardCall.resultAddr p.cpu)).bytes = _
      rw [words]
      exact val
    rw [viewOut, keptReg .x0, keptReg .x1, keptReg .x2, cpu] at field
    simpa only [productView, tableInput, view_mem, field_words_view] using field
  · exact (congrArg State.pc viewOut).symm.trans (facts.returnPC.trans (keptReg _))
  · exact (congrArg State.status viewOut).symm.trans facts.running
  · exact (congrArg State.sp viewOut).symm.trans (facts.abi.stack.trans stackInView)
  · intro i held
    exact (outReg _).symm.trans ((facts.abi.x18_to_x30 i held).trans (keptReg _))


theorem product_physical {base : Address} (entry : State) (p : MulInvocation (mulAt base))
    (cpu : p.cpu = productView base entry) :
    ∃ out events, LinkedExecution (imageAt base) entry events out ∧ ProductPhysical base entry out := by
  obtain ⟨result, facts⟩ := serialFacts p
  obtain ⟨events, walk⟩ := pathOfRun p facts.running
  obtain ⟨out, path, result⟩ := product_lift entry p cpu result facts walk
  exact ⟨out, events, path, result⟩

theorem paired_product_physical {base : Address} (left right : State)
    (a b : MulInvocation (mulAt base)) (viewA : a.cpu = productView base left)
    (viewB : b.cpu = productView base right)
    (same : Crypto.AES128CTR.ARM64.PublicRegisters
      (Crypto.BlsFpMul.ARM64.StandardTrace.publicArgs .entry) a.cpu b.cpu) :
    ∃ outA outB events, events.length = 456 ∧
      LinkedExecution (imageAt base) left events outA ∧ LinkedExecution (imageAt base) right events outB ∧
      ProductPhysical base left outA ∧ ProductPhysical base right outB := by
  obtain ⟨valueA, factsA⟩ := serialFacts a
  obtain ⟨valueB, factsB⟩ := serialFacts b
  obtain ⟨events, length, walkA, walkB⟩ := paired_mul_replay a b same
  obtain ⟨outA, pathA, resultA⟩ := product_lift left a viewA valueA factsA walkA
  obtain ⟨outB, pathB, resultB⟩ := product_lift right b viewB valueB factsB walkB
  exact ⟨outA, outB, events, length, pathA, pathB, resultA, resultB⟩

structure ProductOutcome (site : ProductSite) (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out (site.call.offset + 4)
  output : (readWords out.mem (site.destination origin).base).bytes =
    BlsFpMul.referenceBytes (readWords before.mem (site.left origin).base).bytes
      (readWords before.mem (xArea origin).base).bytes
  frame : ∀ p, ¬(productFrame origin).Contains p → ¬(site.destination origin).Contains p →
    out.mem.cells p = before.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
theorem product_call {base : Address} (site : ProductSite) (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s site.call.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (xArea c.cpu).base).value < modulus) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ ProductOutcome site base c.cpu s out := by
  let entry := entered site.call s
  have transfer := entered_effect site.call base s cur.pc
  have geometry := product_geometry site cur.pc cur.stack
  have invoke := invoke_segment site.call cur.pc (ctx.loaded .wrapper) cur.live
  have inChild : Context base c.cpu entry :=
    ctx.advance invoke (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)
      (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)
  have canonicalEntry : (readWords entry.mem (xArea c.cpu).base).value < modulus := by
    rw [transfer.memory]
    exact canonical
  let child := productInvocationAt site c entry geometry inChild (transfer.live.trans cur.live)
    (site.target cur) (transfer.stack.trans cur.stack) transfer.link canonicalEntry
  obtain ⟨out, _, body, result⟩ := product_physical entry child rfl
  have next : Cursor base c.cpu out (site.call.offset + 4) :=
    ⟨result.returns.trans transfer.link, result.stack.trans (transfer.stack.trans cur.stack),
      (result.saved 19 (by decide)).trans (transfer.input.trans cur.inputPointer),
      (result.saved 20 (by decide)).trans (transfer.output.trans cur.outputPointer),
      (result.saved 21 (by decide)).trans (transfer.header.trans cur.header), result.live⟩
  refine ⟨out, _, invoke.append body, ⟨next, ?_, ?_⟩⟩
  · have val := result.output
    rw [show entry.readReg64 .x2 = (site.destination c.cpu).base from congrArg Region.base geometry.output,
        show entry.readReg64 .x0 = (site.left c.cpu).base from congrArg Region.base geometry.left,
        show entry.readReg64 .x1 = (xArea c.cpu).base from congrArg Region.base geometry.right,
        transfer.memory] at val
    exact val
  · intro a spillAway resultAway
    have outside : ¬(mulScope (mulAt base) entry).exclusive a := by
      change ¬((mulField (entry.readReg64 .x2)).Contains a ∨ (mulFrame entry).Contains a)
      rw [geometry.output, geometry.frame]
      exact fun h => h.elim resultAway spillAway
    exact (result.frame a outside).trans (congrArg (fun m : Arm64.Memory => m.cells a) transfer.memory)

end Crypto.BlsG1Uncompress.ARM64
