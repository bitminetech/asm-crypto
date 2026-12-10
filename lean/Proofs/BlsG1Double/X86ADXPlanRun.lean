import Proofs.BlsG1Double.X86ADXPlanSite

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1Double.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Double.StandardImage (x86ADXCalls)

def checkedSites : List (Stage × Nat) → Nat → Bool
  | [], off => off == zeroOffset
  | (stage, site) :: tail, off =>
    (off + argumentBytes stage == site) && checkFragment off (arguments stage) &&
      decide (instructionAt site = some (call stage site)) &&
      decide (site+5 ≤ byteLength wrapperBytes) && decide (site < 2^64) && checkedSites tail (site+5)

theorem full_sites : checkedSites sites 23 = true := by decide +kernel

theorem same_stages : sites.map Prod.fst = stages := by decide +kernel

theorem same_calls : sites.map Prod.snd = x86ADXCalls := by decide +kernel

def WorkCanonical (work : Fin 10 → Option Nat) : Prop := ∀ i x, work i = some x → x < modulus

private theorem read_canonical {input : Fin 3 → Nat} {work : Fin 10 → Option Nat}
    (ip : ∀ i, input i < modulus) (tmp : WorkCanonical work)
    {operand : BlsG1Double.Operand} {x : Nat} (read : operand.read input work = some x) : x < modulus := by
  cases operand with
  | input i => exact (Option.some.inj read) ▸ ip i
  | temporary i => exact tmp i x read

inductive StagesWalk {base : Val} (c : Invocation base) :
    List (Stage × Nat) → Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : StagesWalk c [] s [] s
  | cons {stage : Stage} {site : Nat} {rest : List (Stage × Nat)} {s out : Cpu} {front tail : List Event}
      (location : Pointers (layout c.cpu) s)
      (entry : s.rip = base+BitVec.ofNat 64 (site-argumentBytes stage))
      (live : s.ms = none)
      (step : StageWalk c stage site s front)
      (next : StagesWalk c rest (outputState base stage site s) tail out) :
      StagesWalk c ((stage,site)::rest) s (front++tail) out

theorem run_plan {base : Val} (c : Invocation base) {plan : List (Stage × Nat)}
    {s : Cpu} {offset : Nat} {input : Fin 3 → Nat} {work result : Fin 10 → Option Nat}
    (checked : checkedSites plan offset = true) (subset : ∀ p ∈ plan, p ∈ sites)
    (atStart : AtWrapper c s offset) (view : View (layout c.cpu) (byteView s.mem) input work)
    (canonical : ∀ i, input i < modulus) (temps : WorkCanonical work)
    (calculated : runPlan Operation.residue input work (plan.map Prod.fst) = some result) :
    ∃ out trace, LinkedReplay (family base) c.authority s trace out ∧ StagesWalk c plan s trace out ∧
      AtWrapper c out zeroOffset ∧ View (layout c.cpu) (byteView out.mem) input result ∧
      PlanExecution (layout c.cpu) (plan.map Prod.fst) (byteView s.mem) (byteView out.mem) := by
  induction plan generalizing s offset work with
  | nil =>
    have same : offset = zeroOffset := beq_iff_eq.mp checked
    have resultSame : work = result := Option.some.inj calculated
    exact ⟨s,[],.nil _,.nil _,same ▸ atStart,resultSame ▸ view,.nil _⟩
  | cons pair tail ih =>
    obtain ⟨stage,site⟩ := pair
    simp only [checkedSites,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨address,fragment⟩,decoded⟩,fits⟩,bound⟩,rest⟩ := checked
    have inSites : (stage,site) ∈ sites := subset _ (by simp)
    have inStages : stage ∈ stages := by
      rw [← same_stages]
      exact List.mem_map.mpr ⟨(stage,site), inSites, rfl⟩
    have inCalls : site ∈ x86ADXCalls := by
      rw [← same_calls]
      exact List.mem_map.mpr ⟨(stage,site), inSites, rfl⟩
    cases a : stage.left.read input work with
    | none => simp [runPlan,a] at calculated
    | some x =>
      cases b : stage.right.read input work with
      | none => simp [runPlan,a,b] at calculated
      | some y =>
        have l : operandValue (layout c.cpu) (byteView s.mem) stage.left < modulus :=
          (view.read a).symm ▸ read_canonical canonical temps a
        have r : operandValue (layout c.cpu) (byteView s.mem) stage.right < modulus :=
          (view.read b).symm ▸ read_canonical canonical temps b
        obtain ⟨head,arrive,localRun,next,effect⟩ := run_site c stage atStart address fragment decoded fits bound
          (c.calleeCanonical _ inStages) (c.resumeCanonical _ inCalls) l r
        have visible := effect.updates_view view (layout_valid c) a b
        have newTemps : WorkCanonical (fun i => if i = stage.output then some (stage.operation.residue x y) else work i) := by
          intro i n seen
          dsimp only at seen
          by_cases here : i = stage.output
          · rw [if_pos here] at seen
            rw [← Option.some.inj seen]
            exact stage.operation.residue_canonical x y
          · rw [if_neg here] at seen
            exact temps i n seen
        obtain ⟨out,tailEvents,later,tailWalk,finish,display,writes⟩ :=
          ih rest (fun q h => subset q (List.mem_cons_of_mem _ h)) next visible newTemps
            (by simpa [runPlan,a,b] using calculated)
        have sitePC : s.rip = base+BitVec.ofNat 64 (site-argumentBytes stage) := by
          have h : site-argumentBytes stage = offset := by omega
          rw [h]; exact atStart.ready.pc
        exact ⟨out,head++tailEvents,arrive.append later,
          .cons atStart.ready.pointers sitePC atStart.ready.live localRun tailWalk,finish,display,.cons effect writes⟩

end Crypto.BlsG1Double.Standard.X86_64.ADX
