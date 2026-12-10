import Proofs.BlsG1Mul.X86ADXSelectCounter

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX

open X86
open Crypto.P256.PointMul.X86_64 (observes)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (DataGrants dataEvents localAccesses operation_checked execute_live_before)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem fixed_arity {i : Instr} {s t : Cpu} {left right : List DataAccess}
    (shape : fragmentForm i = true) (x : localAccesses s i = some left) (y : localAccesses t i = some right) :
    left.length = right.length := by
  rcases Bool.or_eq_true_iff.mp shape with special | regular
  · obtain eq | eq | eq := of_decide_eq_true special
    all_goals
      subst i
      change some ([] : List DataAccess) = some left at x
      change some ([] : List DataAccess) = some right at y
      rw [← Option.some.inj x, ← Option.some.inj y]
  · cases operation_checked regular with
    | scalar form =>
      have sa := Crypto.X86_64.dataAccesses_forms i s form
      have sb := Crypto.X86_64.dataAccesses_forms i t form
      rw [← Crypto.Poly1305.X86_64.scalar_accesses form, x] at sa
      rw [← Crypto.Poly1305.X86_64.scalar_accesses form, y] at sb
      cases viewed : Crypto.X86_64.accessForms i <;> simp_all
    | conditional _ _ _ e | multiply _ _ e | multiplyLow _ _ _ _ e =>
      subst i
      exact congrArg List.length ((Option.some.inj x).symm.trans (Option.some.inj y))
    | multiplyMemory _ _ h e =>
      subst i
      simp only [localAccesses, h, Bool.false_eq_true, if_false, Option.some.injEq] at x y
      rw [← x, ← y]
      rfl

private theorem events_defined {a : Authority} {ops : List Instr} {s : Cpu} (ready : DataGrants a ops s) :
    ∃ events, dataEvents ops s = some events := by
  induction ops generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons i later ih =>
    obtain ⟨⟨first, seen, _⟩, tail⟩ := ready
    obtain ⟨last, back⟩ := ih tail
    exact ⟨first ++ last, by rw [dataEvents, seen, back]; rfl⟩

private theorem events_uncons {i : Instr} {ops : List Instr} {s : Cpu} {events : List DataAccess}
    (defined : dataEvents (i :: ops) s = some events) :
    ∃ first last, localAccesses s i = some first ∧ dataEvents ops (step i s) = some last := by
  cases first : localAccesses s i with
  | none => simp [dataEvents, first] at defined
  | some initial =>
    cases last : dataEvents ops (step i s) with
    | none => simp [dataEvents, first, last] at defined
    | some later => exact ⟨initial, later, rfl, rfl⟩

theorem fragment_public_of_defined {off : Nat} {ops : List Instr} {s t : Cpu}
    (checked : checkFragment off ops = true) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    {events : List DataAccess} (left : dataEvents ops s = some events) (right : dataEvents ops t = some events) :
    parentTrace ops s = parentTrace ops t := by
  induction ops generalizing off s t events with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨_, shape⟩, straight⟩, rest⟩ := checked
    obtain ⟨x, lastS, seenS, dataS⟩ := events_uncons left
    obtain ⟨y, lastT, seenT, dataT⟩ := events_uncons right
    have size := fixed_arity shape seenS seenT
    have same := left.trans right.symm
    have flat : x ++ lastS = y ++ lastT := by
      simpa only [dataEvents, seenS, seenT, dataS, dataT, Option.bind_some, Option.map_some, Option.some.injEq] using same
    obtain ⟨here, back⟩ := List.append_inj flat size
    have first : (s.rip, i, (observes s i).getD []) = (t.rip, i, (observes t i).getD []) := by
      rw [pc, observes_eq, observes_eq, seenS, seenT, here]
    cases tail with
    | nil => exact congrArg (· :: []) first
    | cons j tail =>
      have nextS := execute_live_before (j :: tail) (step i s) liveS
      have nextT := execute_live_before (j :: tail) (step i t) liveT
      have atS := execute_live_before (i :: j :: tail) s liveS
      have atT := execute_live_before (i :: j :: tail) t liveT
      have next : (step i s).rip = (step i t).rip := by
        rw [form_next shape atS nextS (by simpa using straight), form_next shape atT nextT (by simpa using straight), pc]
      exact congrArg₂ List.cons first (ih rest next liveS liveT (back ▸ dataS) dataT)

theorem fragment_public {a b : Authority} {off : Nat} {ops : List Instr} {s t : Cpu}
    (checked : checkFragment off ops = true) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (left : DataGrants a ops s) (right : DataGrants b ops t)
    (same : dataEvents ops s = dataEvents ops t) :
    parentTrace ops s = parentTrace ops t := by
  obtain ⟨_, defined⟩ := events_defined left
  exact fragment_public_of_defined checked pc liveS liveT defined (same.symm.trans defined)

theorem select_step_public {s t : Cpu} (i : Fin 18) (bitS bitT : Bool)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (cursorS : s.regs.get .r8 = BitVec.ofNat 64 (i.val * 8))
    (cursorT : t.regs.get .r8 = BitVec.ofNat 64 (i.val * 8))
    (maskS : s.regs.get .rax = if bitS then -1#64 else 0#64)
    (maskT : t.regs.get .rax = if bitT then -1#64 else 0#64)
    (canonicalS : canonical s.rip = true) (canonicalT : canonical t.rip = true)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (input : s.regs.get .rbp = t.regs.get .rbp) :
    parentTrace selectRound s = parentTrace selectRound t := by
  have left := select_step_events s liveS
  have right := select_step_events t liveT
  have equal : pointAddress s = pointAddress t ∧ inputAddress s = inputAddress t := by
    simp [pointAddress,inputAddress,stack,input,cursorS,cursorT]
  rw [← equal.1, ← equal.2] at right
  exact fragment_public_of_defined checked_blocks.2.2.2.1 pc
    (select_step_effect s i bitS liveS cursorS maskS canonicalS).live
    (select_step_effect t i bitT liveT cursorT maskT canonicalT).live left right

#print axioms select_step_public

end Crypto.BlsG1Mul.Standard.X86_64.ADX
