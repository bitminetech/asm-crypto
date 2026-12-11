import Proofs.Ed25519FePow.RISCV64FreshExit
import Proofs.Ed25519FeMul.RISCV64Public
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePoly_eq observePolyCode_length
  observedPolyReplay powerOutputCode scalarReturn_observedPublic)
open EthLib.Base.ByteOrder (ofLE)

private theorem observe_flow {code : List Op} {known : List Reg} {s t : CPU}
    (checked : (publicPath code known).isSome = true) (flow : PublicFlow known s t) :
    observePolyCode code s = observePolyCode code t := by
  obtain ⟨_, path⟩ := Option.isSome_iff_exists.mp checked
  rw [observePoly_eq, observePoly_eq]
  exact (public_path path flow).1

private theorem zero_public (s t : CPU) : s.reg 0#5 = t.reg 0#5 :=
  (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm

private theorem stack_flow {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    PublicFlow [0, 2] s t := by
  refine ⟨pc, fun r used => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl
  · exact zero_public s t
  · exact sp

private theorem shared_stack {base : Addr} {c d : Invocation base} {s t : CPU}
    (a : Working c s) (b : Working d t) (same : SamePublic c d) :
    s.reg 2#5 = t.reg 2#5 :=
  a.stack.trans ((congrArg (· - 208#64) same.stack).trans b.stack.symm)

theorem entry_paired {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    observePolyCode powerSetup c.cpu = observePolyCode powerSetup d.cpu := by
  apply observe_flow (known := [0, 2, 10, 11, 12]) (by decide +kernel)
  refine ⟨c.entry.trans d.entry.symm, fun r held => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl | rfl
  · exact zero_public _ _
  · exact same.stack
  · exact same.source
  · exact same.table
  · exact same.destination

theorem child_paired {base : Addr} {c d : Invocation base} {square : Bool} {s t : CPU}
    (a : ChildSite c square s) (b : ChildSite d square t) (sp : s.reg 2#5 = t.reg 2#5) :
    childEvents square s = childEvents square t := by
  have pc := a.pc.trans b.pc.symm
  have head := observe_flow (code := mulArgs square) (by cases square <;> decide +kernel) (stack_flow pc sp)
  have left := mulEntry_arguments square s
  have right := mulEntry_arguments square t
  have flow : Crypto.Ed25519.FeMul.RISCV64.SamePublic (mulEntry square s) (mulEntry square t) := by
    refine ⟨a.entryPc.trans b.entryPc.symm, fun r held => ?_⟩
    simp only [Crypto.Ed25519.FeMul.RISCV64.publicRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl
    · exact zero_public _ _
    · change (mulEntry square s).reg 2#5 = (mulEntry square t).reg 2#5
      rw [left.stack, right.stack, sp]
    · change (mulEntry square s).reg 10#5 = (mulEntry square t).reg 10#5
      rw [left.left, right.left, sp]
    · change (mulEntry square s).reg 11#5 = (mulEntry square t).reg 11#5
      rw [left.right, right.right, sp]
    · change (mulEntry square s).reg 12#5 = (mulEntry square t).reg 12#5
      rw [left.result, right.result, sp]
    · change (mulEntry square s).reg 1#5 = (mulEntry square t).reg 1#5
      rw [left.link, right.link, pc]
  obtain ⟨_, runA⟩ := a.native
  obtain ⟨_, runB⟩ := b.native
  have actual := Crypto.Ed25519.FeMul.RISCV64.public_trace runA runB flow
  rw [observedPolyReplay runA, observedPolyReplay runB] at actual
  rw [childEvents, childEvents, head, actual]

attribute [local irreducible] mulOutput probed joined

set_option maxHeartbeats 1200000 in
theorem round_paired {base : Addr} {c d : Invocation base} {i : Fin 255} {s t : CPU}
    (same : SamePublic c d) (a : RoundStart c i s) (b : RoundStart d i t) :
    roundEvents (exponentValue c.cpu) i s = roundEvents (exponentValue d.cpu) i t := by
  have exponent : exponentValue c.cpu = exponentValue d.cpu := congrArg ofLE same.exponent
  have siteA : ChildSite c true s := ⟨a.pc, a.working.stack, a.working.wrapper, a.working.child, a.working.scratch⟩
  have siteB : ChildSite d true t := ⟨b.pc, b.working.stack, b.working.wrapper, b.working.child, b.working.scratch⟩
  have square := child_paired siteA siteB (shared_stack a.working b.working same)
  have carryA := child_carries true s
  have carryB := child_carries true t
  have limbA := probe_limb (mulOutput true s) i (carryA.2.1.trans a.count)
  have limbB := probe_limb (mulOutput true t) i (carryB.2.1.trans b.count)
  have probe : probeEvents (mulOutput true s) = probeEvents (mulOutput true t) := by
    rw [probeEvents, probeEvents, siteA.out_pc, siteB.out_pc, limbA, limbB,
      carryA.2.2, carryB.2.2, a.working.table, b.working.table, same.table]
  obtain ⟨_, testedA⟩ := square_probe a
  obtain ⟨_, testedB⟩ := square_probe b
  obtain ⟨_, doneA⟩ := join_round a
  obtain ⟨_, doneB⟩ := join_round b
  rw [roundEvents, roundEvents, doneA.pc, doneB.pc, joinedEvents, joinedEvents, square, probe, ← exponent]
  cases route : (exponentValue c.cpu).testBit i.val
  · have copy := observe_flow (code := powerSquareCopy) (by decide +kernel)
      (stack_flow (testedA.pc.trans (by rw [exponent]; exact testedB.pc.symm))
        (shared_stack testedA.work testedB.work same))
    simp only [route, Bool.false_eq_true, if_false, copy]
  · have prodA : ChildSite c false (probed s) := ⟨by simpa only [route, if_true] using testedA.pc,
      testedA.work.stack, testedA.work.wrapper, testedA.work.child, testedA.work.scratch⟩
    have prodB : ChildSite d false (probed t) := ⟨by simpa only [← exponent, route, if_true] using testedB.pc,
      testedB.work.stack, testedB.work.wrapper, testedB.work.child, testedB.work.scratch⟩
    have product := child_paired prodA prodB (shared_stack testedA.work testedB.work same)
    simp only [route, if_true, product, prodA.out_pc, prodB.out_pc]

set_option maxHeartbeats 1300000 in
theorem iterate_paired {base : Addr} {c d : Invocation base} (same : SamePublic c d) {s t : CPU}
    (a : RoundStart c 254 s) (b : RoundStart d 254 t)
    (oneA : accumulator s = EthLib.Base.ByteOrder.toLE 32 1)
    (oneB : accumulator t = EthLib.Base.ByteOrder.toLE 32 1) (n : Nat) (bound : n ≤ 255) :
    loopEvents (exponentValue c.cpu) s n = loopEvents (exponentValue d.cpu) t n := by
  induction n with
  | zero => simp only [loopEvents]
  | succ n ih =>
    have more : n < 255 := by omega
    let i : Fin 255 := ⟨254 - n, by omega⟩
    have h := iterate_exact a oneA n (by omega)
    have k := iterate_exact b oneB n (by omega)
    have atA : RoundStart c i (iterate s n) := ⟨by simpa only [more, if_true] using h.pc, h.counter more, h.work⟩
    have atB : RoundStart d i (iterate t n) := ⟨by simpa only [more, if_true] using k.pc, k.counter more, k.work⟩
    rw [loopEvents, loopEvents, ih (by omega)]
    exact congrArg (_ ++ ·) (round_paired same atA atB)

set_option maxRecDepth 8192 in
theorem exit_paired {base : Addr} {c d : Invocation base} {s t : CPU} (same : SamePublic c d)
    (a : Working c s) (b : Working d t) (pc : s.pc = t.pc) : exitEvents s = exitEvents t := by
  have flow : PublicFlow [0, 2, 8] s t := by
    refine ⟨pc, fun r used => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl
    · exact zero_public _ _
    · exact shared_stack a b same
    · change s.reg 8#5 = t.reg 8#5
      rw [a.dest, b.dest, same.destination]
  have stores := observe_flow (code := powerOutputCode) (by decide +kernel) flow
  have effectA := output_effect a
  have effectB := output_effect b
  have regA := effectA.preserved 2#5 (by decide)
  have regB := effectB.preserved 2#5 (by decide)
  have statusPC : (outputStored s).pc = (outputStored t).pc := by rw [effectA.pc, effectB.pc, pc]
  have statusSP := regA.trans ((shared_stack a b same).trans regB.symm)
  have status := observe_flow (code := [successStatus]) (by decide +kernel) (stack_flow statusPC statusSP)
  have exitPC : (outputReady s).pc = (outputReady t).pc := by
    rw [(outputReady_effect s).2.1, (outputReady_effect t).2.1, statusPC]
  have exitSP : (outputReady s).reg 2#5 = (outputReady t).reg 2#5 :=
    ((outputReady_effect s).2.2.2 _ (by decide)).trans (statusSP.trans
      ((outputReady_effect t).2.2.2 _ (by decide)).symm)
  have retCode : powerReturnCode = powerReturnCode.dropLast ++ [scalar .ret 2] := by decide +kernel
  have tail : observePolyCode powerReturnCode (outputReady s) = observePolyCode powerReturnCode (outputReady t) := by
    rw [retCode]
    exact scalarReturn_observedPublic (stack_flow exitPC exitSP) (by decide +kernel)
  rw [exitEvents, exitEvents, stores, status, tail]

end Crypto.Ed25519.FePow.RISCV64
