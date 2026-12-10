import Proofs.BlsFpPow.ARMStandardSquareExact
import Proofs.BlsFpPow.ARMStandardProductPublic

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput)
open EthLib.Cryptography.Bls (Fp)

private theorem square_inputs {base : Word} (c : Invocation base) {s : State} (a : Fp) (n : Nat)
    (site : SquareSite) (work : WorkingMemory c s) (live : s.status = .Running)
    (value : (readWords s.mem (slot c.cpu site.source).base).value = powerValue a n)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    let ready := runDecoded site.args s
    ready.pc = base + BitVec.ofNat 64 site.call.offset ∧ ready.status = .Running ∧
      SlotOperation c ready site.destination site.source site.source := by
  have args := site.arguments s
  have readyPC : (runDecoded site.args s).pc = base + BitVec.ofNat 64 site.call.offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  have src : s.sp + BitVec.ofNat 64 (48 * site.source.val) = (slot c.cpu site.source).base := by rw [slot_base, work.stack]
  have dst : s.sp + BitVec.ofNat 64 (48 * site.destination.val) = (slot c.cpu site.destination).base := by rw [slot_base, work.stack]
  refine ⟨readyPC, args.live.trans live, ⟨work.move args.memory args.stack, args.output.trans dst,
    args.first.trans src, args.second.trans src, ?_, site.separate c, site.separate c⟩⟩
  rw [args.memory]
  change (readWords s.mem (slot c.cpu site.source).base).value < _
  rw [value]
  exact (Fp.powNat a n).lt

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem SquareSite.paired (site : SquareSite) {base : Word} {c d : Invocation base} {s t : State}
    (a b : Fp) (n : Nat) (workS : WorkingMemory c s) (workT : WorkingMemory d t)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (valueS : (readWords s.mem (slot c.cpu site.source).base).value = powerValue a n)
    (valueT : (readWords t.mem (slot d.cpu site.source).base).value = powerValue b n)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 460 ∧ LinkedExecution (imageAt base) s events (site.result s) ∧
      LinkedExecution (imageAt base) t events (site.result t) := by
  obtain ⟨inputPCs, readyS, operandsS⟩ := square_inputs c a n site workS liveS valueS pcS
  obtain ⟨inputPCt, readyT, operandsT⟩ := square_inputs d b n site workT liveT valueT pcT
  obtain ⟨startEvents, prepS, firstS⟩ := wrapper_fragment site.fetched pcS codeS readyS
  obtain ⟨targetEvents, prepT, firstT⟩ := wrapper_fragment site.fetched pcT codeT readyT
  have sameStack : s.sp = t.sp := workS.stack.trans ((congrArg (· - 912#64) stack).trans workT.stack.symm)
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sameStack, fun _ h => (List.not_mem_nil h).elim⟩
  have trace : startEvents = targetEvents := by
    cases site <;> exact (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  have callPair := ProductPublic.for_slots operandsS operandsT stack
  obtain ⟨segment, length, childS, childT⟩ := site.call.paired operandsS operandsT inputPCs inputPCt
    (firstS.keeps_code codeS) (firstT.keeps_code codeT) (firstS.keeps_code mulS) (firstT.keeps_code mulT)
    readyS readyT callPair
  refine ⟨startEvents ++ segment, ?_, firstS.append childS, trace.symm ▸ firstT.append childT⟩
  rw [List.length_append, prepS.event_count, length]
  cases site <;> rfl

end Crypto.BlsFpPow.ARM64.Standard

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Cryptography.Bls (Fp)

private structure SquarePair {base : Word} (c d : Invocation base) (s t u v : State)
    (a b : Fp) (n : Nat) (source : Slot) (offset : Word) (count : Nat) where
  events : List InstructionObservation
  length : events.length = count
  first : LinkedExecution (imageAt base) s events u
  second : LinkedExecution (imageAt base) t events v
  workS : WorkingMemory c u
  workT : WorkingMemory d v
  liveS : u.status = .Running
  liveT : v.status = .Running
  valueS : (readWords u.mem (slot c.cpu source).base).value = powerValue a n
  valueT : (readWords v.mem (slot d.cpu source).base).value = powerValue b n
  tableS : ∀ j : Slot, 2 ≤ j.val → readWords u.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base
  tableT : ∀ j : Slot, 2 ≤ j.val → readWords v.mem (slot d.cpu j).base = readWords t.mem (slot d.cpu j).base
  pcS : u.pc = base + offset
  pcT : v.pc = base + offset
  destS : u.readReg64 .x19 = s.readReg64 .x19
  destT : v.readReg64 .x19 = t.readReg64 .x19
  expS : u.readReg64 .x20 = s.readReg64 .x20
  expT : v.readReg64 .x20 = t.readReg64 .x20
  indexS : u.readReg64 .x21 = s.readReg64 .x21
  indexT : v.readReg64 .x21 = t.readReg64 .x21

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem SquarePair.extend {base : Word} {c d : Invocation base} {s t u v : State}
    {a b : Fp} {n count : Nat} (site : SquareSite)
    (earlier : SquarePair c d s t u v a b n site.source (BitVec.ofNat 64 site.offset) count)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    Nonempty (SquarePair c d s t (site.result u) (site.result v) a b (n + n) site.destination
      (BitVec.ofNat 64 (site.offset + 16)) (count + 460)) := by
  have wrapperS := earlier.first.keeps_code codeS
  have wrapperT := earlier.second.keeps_code codeT
  have productS := earlier.first.keeps_code mulS
  have productT := earlier.second.keeps_code mulT
  obtain ⟨events, count, one, two⟩ := site.paired a b n earlier.workS earlier.workT earlier.liveS earlier.liveT
    earlier.valueS earlier.valueT earlier.pcS earlier.pcT wrapperS wrapperT productS productT stack
  obtain ⟨_, _, valueS, otherS, pcS, _, liveS, workS, _, _, destS, expS, indexS, _, _⟩ :=
    square_step_value_exact c site earlier.workS earlier.liveS earlier.pcS wrapperS productS a n earlier.valueS
  obtain ⟨_, _, valueT, otherT, pcT, _, liveT, workT, _, _, destT, expT, indexT, _, _⟩ :=
    square_step_value_exact d site earlier.workT earlier.liveT earlier.pcT wrapperT productT b n earlier.valueT
  refine ⟨⟨earlier.events ++ events, ?_, earlier.first.append one, earlier.second.append two,
    workS, workT, liveS, liveT, valueS, valueT, ?_, ?_, ?_, ?_, destS.trans earlier.destS, destT.trans earlier.destT, expS.trans earlier.expS, expT.trans earlier.expT, indexS.trans earlier.indexS, indexT.trans earlier.indexT⟩⟩
  · rw [List.length_append, earlier.length, count]
  · intro j bound
    have separate : (slot c.cpu site.destination).Disjoint (slot c.cpu j) := slot_separated c (by cases site <;> simp [SquareSite.destination] <;> omega)
    exact (otherS j separate).trans (earlier.tableS j bound)
  · intro j bound
    have separate : (slot d.cpu site.destination).Disjoint (slot d.cpu j) := slot_separated d (by cases site <;> simp [SquareSite.destination] <;> omega)
    exact (otherT j separate).trans (earlier.tableT j bound)
  · rw [pcS, earlier.pcS, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [pcT, earlier.pcT, BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem four_squares_paired {base : Word} {c d : Invocation base} {s t : State} (a b : Fp) (n : Nat)
    (workS : WorkingMemory c s) (workT : WorkingMemory d t) (liveS : s.status = .Running) (liveT : t.status = .Running)
    (valueS : (readWords s.mem (slot c.cpu 0).base).value = powerValue a n)
    (valueT : (readWords t.mem (slot d.cpu 0).base).value = powerValue b n)
    (pcS : s.pc = base + 280#64) (pcT : t.pc = base + 280#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ outS outT events, events.length = 1840 ∧ LinkedExecution (imageAt base) s events outS ∧
      LinkedExecution (imageAt base) t events outT ∧ WorkingMemory c outS ∧ WorkingMemory d outT ∧
      outS.status = .Running ∧ outT.status = .Running ∧
      (readWords outS.mem (slot c.cpu 0).base).value = powerValue a (n * 16) ∧
      (readWords outT.mem (slot d.cpu 0).base).value = powerValue b (n * 16) ∧
      (∀ j : Slot, 2 ≤ j.val → readWords outS.mem (slot c.cpu j).base = readWords s.mem (slot c.cpu j).base) ∧
      (∀ j : Slot, 2 ≤ j.val → readWords outT.mem (slot d.cpu j).base = readWords t.mem (slot d.cpu j).base) ∧
      outS.pc = base + 344#64 ∧ outT.pc = base + 344#64 ∧
      outS.readReg64 .x19 = s.readReg64 .x19 ∧ outT.readReg64 .x19 = t.readReg64 .x19 ∧
      outS.readReg64 .x20 = s.readReg64 .x20 ∧ outT.readReg64 .x20 = t.readReg64 .x20 ∧
      outS.readReg64 .x21 = s.readReg64 .x21 ∧ outT.readReg64 .x21 = t.readReg64 .x21 := by
  have start : SquarePair c d s t s t a b n 0 280#64 0 :=
    ⟨[], rfl, .nil _ liveS, .nil _ liveT, workS, workT, liveS, liveT, valueS, valueT, (fun _ _ => rfl), (fun _ _ => rfl), pcS, pcT, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨one⟩ := start.extend .first codeS codeT mulS mulT stack
  obtain ⟨two⟩ := one.extend .second codeS codeT mulS mulT stack
  obtain ⟨three⟩ := two.extend .third codeS codeT mulS mulT stack
  obtain ⟨four⟩ := three.extend .fourth codeS codeT mulS mulT stack
  have arithmetic : (((n+n)+(n+n))+((n+n)+(n+n))) + (((n+n)+(n+n))+((n+n)+(n+n))) = n * 16 := by omega
  refine ⟨_, _, four.events, four.length, four.first, four.second, four.workS, four.workT,
    four.liveS, four.liveT, ?_, ?_, four.tableS, four.tableT, four.pcS, four.pcT, four.destS, four.destT, four.expS, four.expT, four.indexS, four.indexT⟩
  · simpa only [SquareSite.destination, arithmetic] using four.valueS
  · simpa only [SquareSite.destination, arithmetic] using four.valueT

end Crypto.BlsFpPow.ARM64.Standard
