import Proofs.BlsG1Uncompress.ARMAdditionAdmission
import Proofs.BlsFp2Mul.ScalarMemory

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFpNeg (Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE toLE_ofLE)

structure AddResult (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out CallSite.sqrt.start
  value : (readWords out.mem (rhsArea origin).base).value =
    ((readWords before.mem (yArea origin).base).value + fourValue) % modulus
  frame : ∀ p, ¬(rhsArea origin).Contains p → out.mem.cells p = before.mem.cells p

private theorem addition_code : checkStraightLine Crypto.BlsFpAdd.ARM64.Standard.program 0 Crypto.BlsFpAdd.ARM64.Standard.standardCode = true := by
  decide +kernel

private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4400000 in
theorem add_four_replay {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.add.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (yArea c.cpu).base).value < modulus) :
    ∃ events, Crypto.Poly1305.ARM64.Replay (Crypto.BlsFpAdd.ARM64.Standard.program (addAt base))
        (entered .add s) Crypto.BlsFpAdd.ARM64.Standard.standardCode events
        (runDecoded Crypto.BlsFpAdd.ARM64.Standard.standardCode (entered .add s)) ∧
      LinkedExecution (imageAt base) s (invokeEvents .add s ++ events)
        (runDecoded Crypto.BlsFpAdd.ARM64.Standard.standardCode (entered .add s)) ∧
      AddResult base c.cpu s (runDecoded Crypto.BlsFpAdd.ARM64.Standard.standardCode (entered .add s)) := by
  let entry := entered .add s
  have enter := entered_effect .add base s cur.pc
  have geo := add_geometry cur
  have front := invoke_segment .add cur.pc (ctx.loaded .wrapper) cur.live
  have inner := ctx.advance front (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) enter.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) enter.memory)
  have atEntry : entry.pc = addAt base := enter.pc
  have ready := add_inputs c atEntry geo inner (by rw [enter.memory]; exact canonical)
  have extent : (Crypto.BlsFp2Mul.fieldRegion (entry.readReg64 .x2)).Valid := by
    change (⟨entry.readReg64 .x2, 48⟩ : Region).Valid
    rw [geo.output]
    exact local_valid c 1280 48 (by decide)
  obtain ⟨written, ret, stack, running, status⟩ := Crypto.BlsFpAdd.ARM64.Standard.entry_serial entry ready
  have memory : Crypto.BlsFp2Mul.FieldWrite entry.mem
      (runDecoded Crypto.BlsFpAdd.ARM64.Standard.standardCode entry).mem (entry.readReg64 .x2)
      (BlsFpAdd.addResidues (readWords entry.mem (entry.readReg64 .x0))
        (readWords entry.mem (entry.readReg64 .x1))) := by
    unfold Crypto.BlsFpAdd.ARM64.Standard.standardCode
    rw [written]
    exact Crypto.BlsFp2Mul.FieldWrite.of_store _ _ _ extent
  have result := Crypto.BlsFpAdd.residues_reference (readWords entry.mem (entry.readReg64 .x0))
    (readWords entry.mem (entry.readReg64 .x1)) (by rw [geo.left, enter.memory]; exact canonical)
    (by rw [geo.right, inner.literal_words c .four (Nat.le_refl 48), c.constants.four]; exact Nat.mod_lt _ (by decide +kernel))
  rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words] at result
  have alive := running.trans (enter.live.trans cur.live)
  have pc : entry.pc = addAt base + BitVec.ofNat 64 0 := by simpa using atEntry
  obtain ⟨events, body⟩ := fragment_replay addition_code pc (inner.loaded .add) alive
  have linked := replay_linked (imageAt := imageAt base) (routine := Image.add) body
    (checkStraightLine_permitted addition_code)
  have saved := decoded_register_frame keepPointers Crypto.BlsFpAdd.ARM64.Standard.standardCode entry (by decide +kernel)
  refine ⟨events, body, front.append linked, ⟨⟨ret.trans enter.link, stack.trans (enter.stack.trans cur.stack),
    (saved.regs 19 (by decide)).trans (enter.input.trans cur.inputPointer),
    (saved.regs 20 (by decide)).trans (enter.output.trans cur.outputPointer),
    (saved.regs 21 (by decide)).trans (enter.header.trans cur.header), alive⟩, ?_, ?_⟩⟩
  · have numeric : (readWords (runDecoded Crypto.BlsFpAdd.ARM64.Standard.standardCode entry).mem (entry.readReg64 .x2)).value =
        ((readWords entry.mem (entry.readReg64 .x0)).value + (readWords entry.mem (entry.readReg64 .x1)).value) % modulus :=
      (congrArg Words.value memory.result).trans result
    rw [geo.output, geo.left, geo.right, inner.literal_words c .four (Nat.le_refl 48),
      c.constants.four, enter.memory] at numeric
    exact numeric
  · intro p outside
    have outsideField : ¬(Crypto.BlsFp2Mul.fieldRegion (entry.readReg64 .x2)).Contains p := by
      change ¬(⟨entry.readReg64 .x2, 48⟩ : Region).Contains p
      rw [geo.output]
      exact outside
    exact (memory.outside p outsideField).trans (congrArg (fun m : Arm64.Memory => m.cells p) enter.memory)


theorem add_four {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.add.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (yArea c.cpu).base).value < modulus) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ AddResult base c.cpu s out := by
  obtain ⟨events, _, path, result⟩ := add_four_replay c cur ctx canonical
  exact ⟨_, _, path, result⟩

theorem paired_add_four {base : Address} (a b : Invocation base) {s t : State}
    (left : Cursor base a.cpu s CallSite.add.start) (right : Cursor base b.cpu t CallSite.add.start)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (stack : a.cpu.sp = b.cpu.sp)
    (canonicalA : (readWords s.mem (yArea a.cpu).base).value < modulus)
    (canonicalB : (readWords t.mem (yArea b.cpu).base).value < modulus) :
    ∃ outA outB trace, trace.length = 5 + Crypto.BlsFpAdd.ARM64.Standard.standardCode.length ∧
      LinkedExecution (imageAt base) s trace outA ∧ LinkedExecution (imageAt base) t trace outB ∧
      AddResult base a.cpu s outA ∧ AddResult base b.cpu t outB := by
  obtain ⟨eventsA, replayA, pathA, resultA⟩ := add_four_replay a left ctxA canonicalA
  obtain ⟨eventsB, replayB, pathB, resultB⟩ := add_four_replay b right ctxB canonicalB
  have ea := entered_effect .add base s left.pc
  have eb := entered_effect .add base t right.pc
  have ga := add_geometry left
  have gb := add_geometry right
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) stack
  have same : Crypto.AES128CTR.ARM64.PublicRegisters (Crypto.Kzg.FrSub.ARM64.publicArgsFor 16 false)
      (entered .add s) (entered .add t) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [ea.pc, eb.pc]
    · rw [ea.stack, eb.stack, left.stack, right.stack, work]
    · intro r member
      change r ∈ ([0, 1, 2, 30] : List (BitVec 5)) at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h <;> subst r
      · change (entered .add s).readReg64 .x0 = (entered .add t).readReg64 .x0
        rw [ga.left, gb.left, y_base, y_base, work]
      · change (entered .add s).readReg64 .x1 = (entered .add t).readReg64 .x1
        rw [ga.right, gb.right] 
      · change (entered .add s).readReg64 .x2 = (entered .add t).readReg64 .x2
        rw [ga.output, gb.output, rhs_base, rhs_base, work]
      · change (entered .add s).readReg64 .lr = (entered .add t).readReg64 .lr
        rw [ea.link, eb.link]
  have events := Crypto.BlsFpAdd.ARM64.Standard.public_trace replayA replayB same
  have frontA := addition_observations base s left.pc
  have frontB := addition_observations base t right.pc
  have traceSame : invokeEvents .add s ++ eventsA = invokeEvents .add t ++ eventsB := by
    rw [frontA, frontB, left.stack, right.stack, work, events]
  refine ⟨_, _, _, ?_, pathA, traceSame.symm ▸ pathB, resultA, resultB⟩
  rw [List.length_append, frontA, invoke_events_length, replayA.event_count]
  rfl

end Crypto.BlsG1Uncompress.ARM64
