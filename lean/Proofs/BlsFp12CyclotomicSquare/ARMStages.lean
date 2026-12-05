import Proofs.BlsFp12CyclotomicSquare.ARMChild

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.BlsFp12Conjugate (slices_disjoint)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open EthLib.Cryptography.Bls (Fp2)

structure Evaluated (v : Values) (op : Operation) (out : Fp2) : Prop where
  first : ∃ a, v.read op.first = some a
  second : ∀ b, op.second = some b → ∃ value, v.read b = some value
  agrees : ∀ w : Values, (∀ a : Operand, ∀ x : Fp2, v.read a = some x → w.read a = some x) →
    op.evaluate w = some out

private theorem binary_evaluated (v : Values) (a b : Operand) (f : Fp2 → Fp2 → Fp2)
    (out : Fp2) (h : f <$> v.read a <*> v.read b = some out) :
    ∃ x y, v.read a = some x ∧ v.read b = some y ∧ f x y = out := by
  cases l : v.read a with
  | none =>
    rw [l] at h
    cases h
  | some x =>
    cases r : v.read b with
    | none =>
      rw [l, r] at h
      cases h
    | some y =>
      rw [l, r] at h
      exact ⟨x, y, rfl, rfl, Option.some.inj h⟩

theorem operation_evaluated {v : Values} {op : Operation} {out : Fp2}
    (h : op.evaluate v = some out) : Evaluated v op out := by
  cases op with
  | multiply a b =>
    obtain ⟨x, y, hx, hy, rfl⟩ := binary_evaluated v a b (· * ·) out h
    refine ⟨⟨x, hx⟩, ?_, ?_⟩
    · intro k same
      have equal : b = k := Option.some.inj same
      subst k
      exact ⟨y, hy⟩
    · intro w same
      simp [Operation.evaluate, same a x hx, same b y hy]
  | add a b =>
    obtain ⟨x, y, hx, hy, rfl⟩ := binary_evaluated v a b (· + ·) out h
    refine ⟨⟨x, hx⟩, ?_, ?_⟩
    · intro k same
      have equal : b = k := Option.some.inj same
      subst k
      exact ⟨y, hy⟩
    · intro w same
      simp [Operation.evaluate, same a x hx, same b y hy]
  | subtract a b =>
    obtain ⟨x, y, hx, hy, rfl⟩ := binary_evaluated v a b (· - ·) out h
    refine ⟨⟨x, hx⟩, ?_, ?_⟩
    · intro k same
      have equal : b = k := Option.some.inj same
      subst k
      exact ⟨y, hy⟩
    · intro w same
      simp [Operation.evaluate, same a x hx, same b y hy]
  | nonresidue a =>
    cases found : v.read a with
    | none => simp [Operation.evaluate, found] at h
    | some x =>
      have eq : x.mulByOnePlusI = out := by simpa [Operation.evaluate, found] using h
      refine ⟨⟨x, found⟩, ?_, ?_⟩
      · intro _ impossible
        cases impossible
      · intro w same
        simp [Operation.evaluate, same a x found, eq]

inductive StagesTrace (base : Word) (initial : Arm64.State) :
    Arm64.State → List (Site × Nat) → List InstructionObservation → Prop where
  | nil (s : Arm64.State) : StagesTrace base initial s [] []
  | cons {s out : Arm64.State} {site : Site} {offset : Nat} {tail : List (Site × Nat)}
      {before during after : List InstructionObservation}
      (pointers : Pointers initial s)
      (prepare : Dispatch base initial s site offset before)
      (child : ChildResult base initial (entered site offset s) out site during)
      (rest : StagesTrace base initial out tail after) :
      StagesTrace base initial s ((site, offset) :: tail) (before ++ (during ++ after))

structure StageResult (base : Word) (initial before out : Arm64.State) (sites : List (Site × Nat))
    (finalValues : Values) (events : List InstructionObservation) : Prop where
  path : LinkedExecution base before events out
  trace : StagesTrace base initial before sites events
  pointers : Pointers initial out
  pc : out.pc = base + 748#64
  live : out.status = .Running
  values : Realizes (layout initial) out.mem finalValues
  saved : ∀ p, (parent initial).Contains p → out.mem.cells p = before.mem.cells p
  outside : ∀ p, ¬(stack initial).Contains p → ¬(layout initial).resultRegion.Contains p →
    out.mem.cells p = before.mem.cells p
  platform : out.readReg64 .x18 = before.readReg64 .x18 ∧ out.vregs = before.vregs ∧
    out.fpsr = before.fpsr ∧ out.tpidrEl0 = before.tpidrEl0

theorem parent_not_work {base : Word} (c : Invocation base) (p : Word)
    (held : (parent c.cpu).Contains p) : ¬(layout c.cpu).workRegion.Contains p := by
  intro hit
  rw [work_slice] at hit
  exact slices_disjoint (stack c.cpu) 384 768 1152 96 c.stackValid
    (by decide) (by change 1152 + 96 ≤ 1248; decide) (by decide) (by decide) p ⟨hit, held⟩

theorem parent_not_child {base : Word} (c : Invocation base) (p : Word)
    (held : (parent c.cpu).Contains p) : ¬(layout c.cpu).child.Contains p := by
  intro hit
  exact slices_disjoint (stack c.cpu) 0 384 1152 96 c.stackValid
    (by decide) (by change 1152 + 96 ≤ 1248; decide) (by decide) (by decide) p ⟨hit, held⟩

theorem output_not_parent {base : Word} (c : Invocation base) (d : Destination) (p : Word)
    (held : (parent c.cpu).Contains p) : ¬(d.region (layout c.cpu)).Contains p := by
  intro hit
  have outer := d.inside (layout_valid c) p hit
  cases d with
  | output =>
    exact c.stackResult p ⟨parent_inside c p held, outer⟩
  | scratch =>
    exact parent_not_work c p held outer

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8500000 in
theorem run_stages {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0)
    (sites : List (Site × Nat)) (pcOffset : Nat) (curr : Arm64.State) (v final : Values)
    (loaded : Loaded base curr) (ctx : Context base c.cpu curr)
    (pointers : Pointers c.cpu curr) (live : curr.status = .Running)
    (pc : curr.pc = base + BitVec.ofNat 64 pcOffset)
    (values : Realizes (layout c.cpu) curr.mem v)
    (bounds : sites.all (fun (site, offset) =>
      decide (offset < 780 ∧ offset % 4 = 0 ∧ 4 * (arguments site).length ≤ offset)) = true)
    (arithmetic : runPlan v (sites.map Prod.fst) = some final)
    (instructions : checkStages pcOffset sites = true) :
    ∃ out events, StageResult base c.cpu curr out sites final events := by
  induction sites generalizing pcOffset curr v with
  | nil =>
    have solved : v = final := Option.some.inj arithmetic
    have done : pcOffset = 748 := beq_iff_eq.mp instructions
    exact ⟨curr, [], .nil _ live, .nil _, pointers, by simpa only [done] using pc,
      live, solved ▸ values, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons head sites ih =>
    obtain ⟨site, offset⟩ := head
    simp only [List.all_cons, Bool.and_eq_true] at bounds
    have access : offset < 780 ∧ offset % 4 = 0 ∧ 4 * (arguments site).length ≤ offset :=
      of_decide_eq_true bounds.1
    obtain ⟨prepEvents, prep⟩ := dispatch c loaded pointers live pc aligned access instructions
    let args := entered site offset curr
    have prepLoad := loaded.advance prep.path
    have eqMem : args.mem = curr.mem := prep.memory
    have argsCtx : Context base c.cpu args := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [eqMem]
      · exact ctx.perms
      · exact ctx.readable
      · exact ctx.modulus
      · exact ctx.inverse
      · exact ctx.square
    have argsVal : Realizes (layout c.cpu) args.mem v := by rw [show args.mem = curr.mem from prep.memory]; exact values
    cases found : site.operation.evaluate v with
    | none =>
      simp only [List.map_cons, Prod.fst, runPlan, found] at arithmetic
      cases arithmetic
    | some a =>
      have evaluated := operation_evaluated found
      obtain ⟨fst, hf⟩ := evaluated.first
      have numeric : ReducedInputs (layout c.cpu) args.mem site.operation :=
        ⟨argsVal.readable hf, by
          intro b hb
          obtain ⟨snd, hs⟩ := evaluated.second b hb
          exact argsVal.readable hs⟩
      obtain ⟨mid, childEvents, child⟩ := child_execution c site prepLoad argsCtx prep.located numeric
      have post := argsCtx.after_call c child.path child.step
      have selected := evaluated.agrees (memoryValues (layout c.cpu) args.mem) (fun _ _ => argsVal.decode_read)
      obtain ⟨w, model, stored⟩ := child.step.sound
      have eq : w = a := Option.some.inj (model.symm.trans selected)
      have nextValues := argsVal.store (layout_valid c) child.step a (by rw [eq] at stored; exact stored)
      have nextArith : runPlan (v.store a site.destination) (List.map Prod.fst sites) = some final := by
        simpa only [List.map_cons, Prod.fst, runPlan, found, Option.bind_some] using arithmetic
      have nextProof : checkStages (offset + 4) sites = true := by
        simp only [checkStages, Bool.and_eq_true] at instructions
        exact instructions.2
      have nextPC : mid.pc = base + BitVec.ofNat 64 (offset + 4) := child.ret.trans prep.link
      obtain ⟨out, restEvents, rest⟩ := ih (offset + 4) mid (v.store a site.destination)
        (prepLoad.advance child.path) post (child.pointers prep.pointers) child.live nextPC nextValues
        bounds.2 nextArith nextProof
      have hold := dispatch_frame site offset curr
      refine ⟨out, prepEvents ++ (childEvents ++ restEvents), prep.path.append (child.path.append rest.path),
        .cons pointers prep child rest.trace, rest.pointers, rest.pc, rest.live, rest.values,
        ?_, ?_, ?_⟩
      · intro p save
        exact (rest.saved p save).trans ((child.step.frame p (parent_not_child c p save)
          (output_not_parent c site.destination p save)).trans (congrArg (·.cells p) prep.memory))
      · intro p outsideStack outsideResult
        have away : ¬(site.destination.region (layout c.cpu)).Contains p := by
          intro hit
          have pos := output_partition c site.destination p (by
            rw [Destination.fp2Region_address]; exact hit)
          exact pos.elim outsideStack outsideResult
        exact (rest.outside p outsideStack outsideResult).trans ((child.step.frame p
          (fun hit => outsideStack (child_inside c p hit)) away).trans (congrArg (·.cells p) prep.memory))
      · exact ⟨rest.platform.1.trans ((child.registers.regs 18#5 (by decide)).trans hold.1),
          rest.platform.2.1.trans (child.registers.vectors.trans hold.2.1),
          rest.platform.2.2.1.trans (child.registers.fpsr.trans hold.2.2.1),
          rest.platform.2.2.2.trans (child.registers.threadPointer.trans hold.2.2.2)⟩

end Crypto.BlsFp12CyclotomicSquare.ARM64
