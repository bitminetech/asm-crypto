import Proofs.Ed25519ScalarReduce.ARMEvents

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect)

structure SameArguments (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  first : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  third : s.readReg64 .x2 = t.readReg64 .x2
  fourth : s.readReg64 .x3 = t.readReg64 .x3

private theorem public_dispatch {s t : Arm64.State} (same : SameArguments s t) (delta : Addr) :
    PublicRegisters Crypto.P256.ModMul.ARM64.publicArgs (linkedBranch s delta) (linkedBranch t delta) := by
  have left := linkedBranch_effect s delta
  have right := linkedBranch_effect t delta
  refine ⟨left.target.trans ((congrArg (· + delta) same.pc).trans right.target.symm),
    (branch_sp s delta).trans (same.sp.trans (branch_sp t delta).symm), ?_⟩
  intro r included
  simp only [Crypto.P256.ModMul.ARM64.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at included
  rcases included with rfl | rfl | rfl | rfl | rfl
  · exact (branch_gpr s delta 0 (by decide)).trans (same.first.trans (branch_gpr t delta 0 (by decide)).symm)
  · exact (branch_gpr s delta 1 (by decide)).trans (same.second.trans (branch_gpr t delta 1 (by decide)).symm)
  · exact (branch_gpr s delta 2 (by decide)).trans (same.third.trans (branch_gpr t delta 2 (by decide)).symm)
  · exact (branch_gpr s delta 3 (by decide)).trans (same.fourth.trans (branch_gpr t delta 3 (by decide)).symm)
  · exact left.link.trans ((congrArg (· + 4) same.pc).trans right.link.symm)

theorem multiply_events_public {base : Addr} {s t : Arm64.State} {off : Nat}
    (same : SameArguments s t) (pc : s.pc = base + BitVec.ofNat 64 off)
    (codeS : (Text.program base .multiply).CodeLoaded s.mem)
    (codeT : (Text.program base .multiply).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (inputS : MulInputs (linkedBranch s (mulDelta - BitVec.ofNat 64 off)))
    (inputT : MulInputs (linkedBranch t (mulDelta - BitVec.ofNat 64 off))) :
    multiplyEvents s (mulDelta - BitVec.ofNat 64 off) = multiplyEvents t (mulDelta - BitVec.ofNat 64 off) := by
  let delta := mulDelta - BitVec.ofNat 64 off
  have left := linkedBranch_effect s delta
  have right := linkedBranch_effect t delta
  have textS : (Text.program base .multiply).CodeLoaded (linkedBranch s delta).mem := by
    rw [left.memory]
    exact codeS
  have textT : (Text.program base .multiply).CodeLoaded (linkedBranch t delta).mem := by
    rw [right.memory]
    exact codeT
  obtain ⟨_, sRun, _, _, _⟩ :=
    multiply_body _ (branch_target mulDelta pc) textS (left.status.trans liveS) inputS
  obtain ⟨_, tRun, _, _, _⟩ :=
    multiply_body _ (branch_target mulDelta (same.pc.symm.trans pc)) textT (right.status.trans liveT) inputT
  have body := ScalarMul.ARM64.publicTrace sRun tRun (public_dispatch same delta)
  rw [replay_observations sRun, replay_observations tRun] at body
  exact congrArg₂ List.cons (call_observation_public delta same.pc same.sp) body

theorem addition_events_public {base : Addr} {s t : Arm64.State} {off : Nat}
    (same : SameArguments s t) (pc : s.pc = base + BitVec.ofNat 64 off)
    (codeS : (Text.program base .addition).CodeLoaded s.mem)
    (codeT : (Text.program base .addition).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (inputS : Crypto.Ed25519.ScalarAdd.ARM64.Access (linkedBranch s (addDelta - BitVec.ofNat 64 off)))
    (inputT : Crypto.Ed25519.ScalarAdd.ARM64.Access (linkedBranch t (addDelta - BitVec.ofNat 64 off))) :
    addEvents s (addDelta - BitVec.ofNat 64 off) = addEvents t (addDelta - BitVec.ofNat 64 off) := by
  let delta := addDelta - BitVec.ofNat 64 off
  have left := linkedBranch_effect s delta
  have right := linkedBranch_effect t delta
  have textS : (Text.program base .addition).CodeLoaded (linkedBranch s delta).mem := by
    rw [left.memory]
    exact codeS
  have textT : (Text.program base .addition).CodeLoaded (linkedBranch t delta).mem := by
    rw [right.memory]
    exact codeT
  obtain ⟨_, sRun, _, _, _⟩ :=
    add_body _ (branch_target addDelta pc) textS (left.status.trans liveS) inputS
  obtain ⟨_, tRun, _, _, _⟩ :=
    add_body _ (branch_target addDelta (same.pc.symm.trans pc)) textT (right.status.trans liveT) inputT
  have body := Crypto.Ed25519.ScalarAdd.ARM64.public_trace sRun tRun (public_dispatch same delta)
  rw [replay_observations sRun, replay_observations tRun] at body
  exact congrArg₂ List.cons (call_observation_public delta same.pc same.sp) body

end Crypto.Ed25519.ScalarReduce.ARM64
