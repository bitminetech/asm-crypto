import Proofs.Ed25519PointDecode.X86BodyGrants
import Proofs.Ed25519PointEncode.X86WrapperPaired

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.X86_64 (linear)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.Poly1305.X86_64 (operationChecked execute_live_before)
open Crypto.X25519.Mul.X86_64 (linear_address tickBytes)
open Crypto.Ed25519.PointEncode.X86_64 (blockObservation_eq_scalar)
open Crypto.Ed25519.PublicKey.X86_64 (callerReturn_tracePublic)

private theorem observation_same {i : Instr} {s t : Cpu}
    (member : i ∈ ordinaryOps) (safe : (accessRecipe i).all recipeSafe = true)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (out : s.regs.get .rbx = t.regs.get .rbx) :
    Crypto.BlsFpNeg.X86_64.localAccesses s i = Crypto.BlsFpNeg.X86_64.localAccesses t i := by
  rw [ordinaryObserves member s, ordinaryObserves member t]
  apply congrArg some
  apply List.map_congr_left
  intro recipe h
  have use := List.all_eq_true.mp safe _ h
  simp only [recipeSafe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at use
  rcases use with ⟨reg, _⟩ | ⟨⟨_, reg⟩, _⟩
  · simp only [recipeEvent, reg, sp]
  · simp only [recipeEvent, reg, out]

private theorem ordinary_trace {code : List Instr} {s t : Cpu}
    (members : ∀ i ∈ code, i ∈ ordinaryOps)
    (safe : (code.flatMap accessRecipe).all recipeSafe = true)
    (straight : code.dropLast.all (fun i => operationChecked i.op && linear i) = true)
    (liveS : (run code s).ms = none) (liveT : (run code t).ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rbx = t.regs.get .rbx) : blockObservation code s = blockObservation code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    have sep : (accessRecipe i).all recipeSafe = true ∧ (tail.flatMap accessRecipe).all recipeSafe = true := by
      simpa only [List.flatMap_cons, List.all_append, Bool.and_eq_true] using safe
    have member := members i List.mem_cons_self
    simp only [blockObservation, pc, observation_same member sep.1 sp out]
    cases tail with
    | nil => rfl
    | cons j tail =>
      have rules : (operationChecked i.op && linear i) = true ∧
          (j :: tail).dropLast.all (fun i => operationChecked i.op && linear i) = true := by
        simpa only [List.dropLast_cons₂, List.all_cons, Bool.and_eq_true] using straight
      have restS : (run (j :: tail) (step i s)).ms = none := liveS
      have restT : (run (j :: tail) (step i t)).ms = none := liveT
      have nextS := execute_live_before (j :: tail) (step i s) restS
      have nextT := execute_live_before (j :: tail) (step i t) restT
      have regsS := ordinaryRegs member s (execute_live_before _ _ liveS) nextS
      have regsT := ordinaryRegs member t (execute_live_before _ _ liveT) nextT
      have pcS : (step i s).rip = s.rip + BitVec.ofNat 64 i.len := by
        simpa [tickBytes] using linear_address s [i] (by simpa using rules.1) nextS
      have pcT : (step i t).rip = t.rip + BitVec.ofNat 64 i.len := by
        simpa [tickBytes] using linear_address t [i] (by simpa using rules.1) nextT
      rw [ih (fun k h => members k (List.mem_cons_of_mem i h)) sep.2 rules.2 restS restT
        (pcS.trans ((congrArg (· + BitVec.ofNat 64 i.len) pc).trans pcT.symm))
        (regsS.1.trans (sp.trans regsT.1.symm)) (regsS.2.trans (out.trans regsT.2.symm))]

set_option maxRecDepth 16000 in
theorem ControlFragment.observedPublic (f : ControlFragment) {s t : Cpu}
    (liveS : s.ms = none) (liveT : t.ms = none)
    (endS : (run f.code s).ms = none) (endT : (run f.code t).ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (output : s.regs.get .rbx = t.regs.get .rbx) :
    blockObservation f.code s = blockObservation f.code t := by
  by_cases tail : f = .returnToCaller
  · subst f
    simp only [ControlFragment.code, blockObservation_eq_scalar]
    exact callerReturn_tracePublic 360#64 7 pc sp liveS liveT
  have ordinary : f ∈ ordinaryBody := by cases f <;> simp_all [ordinaryBody]
  apply ordinary_trace (fun _ h => bodyOpsMem ordinary h) (recipeCertificate f ordinary).1
    _ endS endT pc sp output
  cases f <;> first | decide +kernel | contradiction

end Crypto.Ed25519.PointDecode.X86_64
