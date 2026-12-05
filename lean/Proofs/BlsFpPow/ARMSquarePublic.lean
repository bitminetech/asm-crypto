import Proofs.BlsFpPow.ARMSquare
import Proofs.BlsFpPow.ARMProductPublic

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem square_inputs {base : Word} (c : Invocation base) {s : State} {n : Nat}
    (site : SquareSite) (a : Accumulator c s n) (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    let ready := runDecoded squareArgs s
    ready.pc = base + BitVec.ofNat 64 site.call.offset ∧ ready.status = .Running ∧ SlotOperation c ready 0 0 0 := by
  have args := prepare_square s
  have readyPC : (runDecoded squareArgs s).pc = base + BitVec.ofNat 64 site.call.offset := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  have same : s.sp = (slot c.cpu 0).base := a.frame.working.stack.trans (slot_zero c).symm
  refine ⟨readyPC, args.live.trans a.frame.active, ⟨a.frame.working.move args.memory args.stack,
    args.destination.trans same, args.first.trans same, args.second.trans same, ?_⟩⟩
  change (readWords (runDecoded squareArgs s).mem _).value < _
  rw [args.memory]
  exact a.reduced

set_option maxRecDepth 15000 in
theorem SquareSite.paired (site : SquareSite) {base : Word} {c d : Invocation base} {s t : State} {n : Nat}
    (a : Accumulator c s n) (b : Accumulator d t n)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ events, events.length = 455 ∧ LinkedExecution (imageAt base) s events (site.result s) ∧
      LinkedExecution (imageAt base) t events (site.result t) := by
  obtain ⟨inputPCs, liveS, operandsS⟩ := square_inputs c site a pcS
  obtain ⟨inputPCt, liveT, operandsT⟩ := square_inputs d site b pcT
  obtain ⟨startEvents, prepS, firstS⟩ := wrapper_fragment site.fetched pcS codeS liveS
  obtain ⟨_, prepT, firstT⟩ := wrapper_fragment site.fetched pcT codeT liveT
  have sameStack : s.sp = t.sp := a.frame.working.stack.trans
    ((congrArg (· - 912#64) stack).trans b.frame.working.stack.symm)
  have known : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sameStack, fun _ h => (List.not_mem_nil h).elim⟩
  have trace := (replay_public prepS prepT known (by intro h; contradiction) (by decide +kernel)).1
  have callPair := ProductPublic.for_slots operandsS operandsT stack
  obtain ⟨segment, length, childS, childT⟩ := site.call.paired inputPCs inputPCt (firstS.keeps_code codeS)
    (firstT.keeps_code codeT) (firstS.keeps_code mulS) (firstT.keeps_code mulT) liveS liveT
    (operandsS.child c site.call inputPCs) (operandsT.child d site.call inputPCt) callPair
  refine ⟨startEvents ++ segment, ?_, firstS.append childS, trace.symm ▸ firstT.append childT⟩
  rw [List.length_append, prepS.event_count, length]
  rfl

private structure SquareRound {base : Word} (c d : Invocation base) (s t u v : State)
    (n : Nat) (offset : Word) (count : Nat) where
  events : List InstructionObservation
  length : events.length = count
  first : LinkedExecution (imageAt base) s events u
  second : LinkedExecution (imageAt base) t events v
  accumS : Accumulator c u n
  accumT : Accumulator d v n
  pcS : u.pc = base + offset
  pcT : v.pc = base + offset
  indexS : u.readReg64 .x21 = s.readReg64 .x21
  indexT : v.readReg64 .x21 = t.readReg64 .x21

set_option maxRecDepth 16000 in
private theorem SquareRound.extend {base : Word} {c d : Invocation base} {s t u v : State} {n count : Nat}
    (site : SquareSite) (earlier : SquareRound c d s t u v n (BitVec.ofNat 64 site.offset) count)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    Nonempty (SquareRound c d s t (site.result u) (site.result v) (n + n) (BitVec.ofNat 64 (site.offset + 16)) (count + 455)) := by
  have currentS := earlier.first.keeps_code codeS
  have currentT := earlier.second.keeps_code codeT
  have productS := earlier.first.keeps_code mulS
  have productT := earlier.second.keeps_code mulT
  obtain ⟨events, count, one, two⟩ := site.paired earlier.accumS earlier.accumT earlier.pcS earlier.pcT
    currentS currentT productS productT stack
  obtain ⟨_, _, accumS, pcS, indexS⟩ := square_replay c site earlier.accumS earlier.pcS currentS productS
  obtain ⟨_, _, accumT, pcT, indexT⟩ := square_replay d site earlier.accumT earlier.pcT currentT productT
  refine ⟨⟨earlier.events ++ events, ?_, earlier.first.append one, earlier.second.append two, accumS, accumT,
    ?_, ?_, indexS.trans earlier.indexS, indexT.trans earlier.indexT⟩⟩
  · rw [List.length_append, earlier.length, count]
  · rw [pcS, earlier.pcS, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [pcT, earlier.pcT, BitVec.add_assoc, ← BitVec.ofNat_add]

set_option maxRecDepth 18000 in
theorem four_squares_paired {base : Word} {c d : Invocation base} {s t : State} {n : Nat}
    (left : Accumulator c s n) (right : Accumulator d t n) (pcS : s.pc = base + 280#64) (pcT : t.pc = base + 280#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) :
    ∃ outS outT events, events.length = 1820 ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      Accumulator c outS (n * 16) ∧ Accumulator d outT (n * 16) ∧ outS.pc = base + 344#64 ∧ outT.pc = base + 344#64 ∧
      outS.readReg64 .x21 = s.readReg64 .x21 ∧ outT.readReg64 .x21 = t.readReg64 .x21 := by
  have start : SquareRound c d s t s t n 280#64 0 := ⟨[], rfl, .nil _ left.frame.active, .nil _ right.frame.active,
    left, right, pcS, pcT, rfl, rfl⟩
  obtain ⟨one⟩ := start.extend .first codeS codeT mulS mulT stack
  obtain ⟨two⟩ := one.extend .second codeS codeT mulS mulT stack
  obtain ⟨three⟩ := two.extend .third codeS codeT mulS mulT stack
  obtain ⟨four⟩ := three.extend .fourth codeS codeT mulS mulT stack
  have count : n + n + (n + n) + (n + n + (n + n)) + (n + n + (n + n) + (n + n + (n + n))) = n * 16 := by omega
  exact ⟨_, _, four.events, four.length, four.first, four.second, count ▸ four.accumS, count ▸ four.accumT,
    four.pcS, four.pcT, four.indexS, four.indexT⟩

end Crypto.BlsFpPow.ARM64
