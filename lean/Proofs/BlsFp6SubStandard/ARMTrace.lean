import Proofs.BlsFp6SubStandard.ARMTraceFrames

namespace Crypto.BlsFp6SubStandard.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp2SubStandard.ARM64 (entered entered_fields publicEntry)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public call_observation_public)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem child_public {base : Word} {a b : Call base} {i : Fin 3} {s t : State}
    (l : Stage a i s) (r : Stage b i t) (same : PublicRegisters publicEntry a.cpu b.cpu)
    (link : s.readReg64 .lr = t.readReg64 .lr) :
    l.route.observations = r.route.observations := by
  apply Crypto.BlsFp2SubStandard.ARM64.paired_trace l.route r.route
  refine ⟨l.ready.pc.trans r.ready.pc.symm,
    l.ready.sp.trans ((congrArg (· - 48#64) same.stack).trans r.ready.sp.symm), ?_⟩
  intro reg used
  simp [publicEntry] at used
  rcases used with h | h | h | h <;> subst reg
  · change s.readReg64 .x0 = t.readReg64 .x0
    rw [l.ready.left, r.ready.left]
    exact congrArg (· + BitVec.ofNat 64 (laneOffset i)) (same.values 0 (by decide))
  · change s.readReg64 .x1 = t.readReg64 .x1
    rw [l.ready.right, r.ready.right]
    exact congrArg (· + BitVec.ofNat 64 (laneOffset i)) (same.values 1 (by decide))
  · change s.readReg64 .x2 = t.readReg64 .x2
    rw [l.ready.dst, r.ready.dst]
    exact congrArg (· + BitVec.ofNat 64 (laneOffset i)) (same.values 2 (by decide))
  · exact link

private theorem after_public {base : Word} {a b : Call base} {i : Fin 3} {s t : State}
    (l : Stage a i s) (r : Stage b i t)
    (left : PointerRegisters a.cpu s) (right : PointerRegisters b.cpu t)
    (same : PublicRegisters publicEntry a.cpu b.cpu)
    (pc : l.out.pc = r.out.pc) :
    PublicRegisters [19#5, 20#5, 21#5] l.out r.out := by
  have lp := child_pointers left l.effect
  have rp := child_pointers right r.effect
  refine ⟨pc, l.effect.sp.trans (l.ready.sp.trans
    ((congrArg (· - 48#64) same.stack).trans (r.ready.sp.symm.trans r.effect.sp.symm))), ?_⟩
  intro reg held
  simp only [List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with h | h | h <;> subst reg
  · exact lp.a.trans ((same.values 0 (by decide)).trans rp.a.symm)
  · exact lp.b.trans ((same.values 1 (by decide)).trans rp.b.symm)
  · exact lp.dest.trans ((same.values 2 (by decide)).trans rp.dest.symm)

theorem paired_trace {base : Word} {a b : Call base} (l : Run a) (r : Run b)
    (same : PublicRegisters publicEntry a.cpu b.cpu) : l.trace = r.trace := by
  have entry := entry_public l.entryReplay r.entryReplay same
  have first : instructionObservation (branch 28) (entered a.cpu) =
      instructionObservation (branch 28) (entered b.cpu) := call_observation_public (BitVec.ofInt 64 (Image.arm64ChildDelta - 28))
    ((entered_fields a.cpu).2.2.2.1.trans
      ((congrArg (· + 28#64) same.pc).trans (entered_fields b.cpu).2.2.2.1.symm))
    (congrArg (· - 48#64) same.stack)
  have lowLink := (invoke_link base 28 (entered a.cpu)).trans (invoke_link base 28 (entered b.cpu)).symm
  have low := child_public l.low r.low same lowLink
  have lowL := start_pointers base a.cpu
  have lowR := start_pointers base b.cpu
  have lowPublic := after_public l.low r.low lowL lowR same
    (l.low.effect.pc.trans (lowLink.trans r.low.effect.pc.symm))
  have cross1 := replay_public l.midReplay r.midReplay lowPublic
    (fun h => by contradiction) (by decide +kernel)
  have second : instructionObservation (branch 44) (midState 1 l.low.out) =
      instructionObservation (branch 44) (midState 1 r.low.out) := call_observation_public (BitVec.ofInt 64 (Image.arm64ChildDelta - 44)) cross1.2.pc cross1.2.stack
  have midLink := (invoke_link base 44 (midState 1 l.low.out)).trans
    (invoke_link base 44 (midState 1 r.low.out)).symm
  have mid := child_public l.mid r.mid same midLink
  have midL := next_pointers base 1 (child_pointers lowL l.low.effect)
  have midR := next_pointers base 1 (child_pointers lowR r.low.effect)
  have midPublic := after_public l.mid r.mid midL midR same
    (l.mid.effect.pc.trans (midLink.trans r.mid.effect.pc.symm))
  have cross2 := replay_public l.highReplay r.highReplay midPublic
    (fun h => by contradiction) (by decide +kernel)
  have third : instructionObservation (branch 60) (midState 2 l.mid.out) =
      instructionObservation (branch 60) (midState 2 r.mid.out) := call_observation_public (BitVec.ofInt 64 (Image.arm64ChildDelta - 60)) cross2.2.pc cross2.2.stack
  have highLink := (invoke_link base 60 (midState 2 l.mid.out)).trans
    (invoke_link base 60 (midState 2 r.mid.out)).symm
  have high := child_public l.high r.high same highLink
  have highL := next_pointers base 2 (child_pointers midL l.mid.effect)
  have highR := next_pointers base 2 (child_pointers midR r.mid.effect)
  have highPublic := after_public l.high r.high highL highR same
    (l.high.effect.pc.trans (highLink.trans r.high.effect.pc.symm))
  have ret := l.state.2.1.trans ((same.values 30 (by decide)).trans r.state.2.1.symm)
  have exit := exit_public l.exitReplay r.exitReplay highPublic.pc highPublic.stack ret
  unfold Run.trace
  rw [entry, first, low, cross1.1, second, mid, cross2.1, third, high, exit]

end Crypto.BlsFp6SubStandard.ARM64
