import Proofs.X25519Invert.RISCV64Loop

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow public_path publicPath)
open Crypto.X25519.Mul.Standard.RISCV64 (publicRegisters public_trace)

abbrev NativeOp := Crypto.Poly1305.RISCV64.Op

def lift (op : NativeOp) : Op := .core (.core op)

def project : Op → Option NativeOp
  | .core (.core op) => some op
  | _ => none

def projectAll : List Op → Option (List NativeOp)
  | [] => some []
  | op :: rest => (project op).bind (fun native => (projectAll rest).map (native :: ·))

theorem project_lift {ops : List Op} {coreOps : List NativeOp} (h : projectAll ops = some coreOps) :
    ops = coreOps.map lift := by
  induction ops generalizing coreOps with
  | nil =>
    have empty : ([] : List NativeOp) = coreOps := Option.some.inj h
    rw [← empty]
    rfl
  | cons op rest ih =>
    change (project op).bind _ = some coreOps at h
    obtain ⟨inside, atHead, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨remaining, restEq, out⟩ := Option.map_eq_some_iff.mp tail
    have head : op = lift inside := by
      cases op with
      | shiftRight => cases atHead
      | core ext =>
        cases ext
        case core inner => exact congrArg lift (Option.some.inj atHead)
        all_goals cases atHead
    rw [← out, List.map_cons, head, ih restEq]

theorem execute_lift (ops : List NativeOp) (s : CPU) :
    execute (ops.map lift) s = Crypto.Poly1305.RISCV64.execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.map_cons, execute, Crypto.Poly1305.RISCV64.execute, List.foldl_cons]
    exact ih (op.step s)

theorem observations_lift (ops : List NativeOp) (s : CPU) :
    observations (ops.map lift) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    change op.accesses s :: observations (tail.map lift) (op.step s) = _
    rw [ih]
    rfl

theorem public_fragment {ops : List Op} {s t : CPU} {regs final : List Reg}
    (same : PublicFlow regs s t) (cert : (projectAll ops).bind (fun program => publicPath program regs) = some final) :
    observations ops s = observations ops t ∧ PublicFlow final (execute ops s) (execute ops t) := by
  obtain ⟨code, parsed, scan⟩ := Option.bind_eq_some_iff.mp cert
  rw [project_lift parsed, observations_lift, observations_lift, execute_lift, execute_lift]
  exact public_path scan same

private theorem CallSite.setup_public (site : CallSite) {s t : CPU}
    (same : PublicFlow [0#5, 2#5, 19#5] s t) : observations site.setup s = observations site.setup t := by
  have check : ((projectAll site.setup).bind fun program => publicPath program [0#5, 2#5, 19#5]) =
      some [12#5, 11#5, 10#5, 0#5, 2#5, 19#5] := by cases site <;> decide +kernel
  exact (public_fragment same check).1

private theorem CallSite.public_callee (site : CallSite) {s t : CPU} (pc : s.pc = t.pc)
    (stack : s.reg 2#5 = t.reg 2#5) (source : s.reg 19#5 = t.reg 19#5) :
    PublicFlow publicRegisters (site.callee s) (site.callee t) := by
  obtain ⟨pcS, leftS, rightS, dstS, _, keepS⟩ := site.prepare_effect s
  obtain ⟨pcT, leftT, rightT, dstT, _, keepT⟩ := site.prepare_effect t
  have prepPC : (site.prepare s).pc = (site.prepare t).pc := pcS.trans ((congrArg (· + 6#64) pc).trans pcT.symm)
  have link (u : CPU) : (site.callee u).reg 1#5 = (site.prepare u).pc + 4#64 := by
    change (site.enter (site.prepare u)).reg 1#5 = _
    rw [site.effect]
    change ((site.prepare u).put 1#5 ((site.prepare u).pc + 4#64)).reg 1#5 = _
    simp [Crypto.RISCV64.reg_put]
  refine ⟨?_, ?_⟩
  · change (site.enter (site.prepare s)).pc = (site.enter (site.prepare t)).pc
    rw [site.effect, site.effect]
    exact congrArg (· + site.displacement) prepPC
  · intro r seen
    simp only [publicRegisters, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl
    · exact (site.enter_keeps _ _ (by decide)).trans ((keepS _ (by decide) (by decide) (by decide)).trans
        (stack.trans ((keepT _ (by decide) (by decide) (by decide)).symm.trans (site.enter_keeps _ _ (by decide)).symm)))
    · exact (site.enter_keeps _ _ (by decide)).trans (leftS.trans ((congrArg (· + site.leftOffset) stack).trans
        (leftT.symm.trans (site.enter_keeps _ _ (by decide)).symm)))
    · have args : site.rightAddress s = site.rightAddress t := by
        cases site <;> simp only [CallSite.rightAddress, stack, source]
      exact (site.enter_keeps _ _ (by decide)).trans (rightS.trans (args.trans
        (rightT.symm.trans (site.enter_keeps _ _ (by decide)).symm)))
    · exact (site.enter_keeps _ _ (by decide)).trans (dstS.trans ((congrArg (· + site.destOffset) stack).trans
        (dstT.symm.trans (site.enter_keeps _ _ (by decide)).symm)))
    · exact (link s).trans ((congrArg (· + 4#64) prepPC).trans (link t).symm)

theorem CallSite.events_public (site : CallSite) {base : Addr} {s t : CPU}
    (startS : s.pc = base + BitVec.ofNat 64 site.prepareOffset) (startT : t.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (stack : s.reg 2#5 = t.reg 2#5) (source : s.reg 19#5 = t.reg 19#5) (codeS : LinkedCodeLoaded base s.mem) (codeT : LinkedCodeLoaded base t.mem)
    (rightsS : CodeRights base s) (rightsT : CodeRights base t) (grantsS : StackGrants s) (grantsT : StackGrants t) :
    site.events s = site.events t ∧ (site.product s).pc = (site.product t).pc := by
  obtain ⟨_, productS, _, bodyS⟩ := site.execute_product startS codeS rightsS grantsS
  obtain ⟨_, productT, _, bodyT⟩ := site.execute_product startT codeT rightsT grantsT
  have pc := startS.trans startT.symm
  have args : PublicFlow [0#5, 2#5, 19#5] s t := ⟨pc, by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rfl
    · exact stack
    · exact source⟩
  have prep := site.setup_public args
  have destination : (site.prepare s).pc = (site.prepare t).pc :=
    (site.prepare_effect s).1.trans ((congrArg (· + 6#64) pc).trans (site.prepare_effect t).1.symm)
  have call : site.op.accesses (site.prepare s) = site.op.accesses (site.prepare t) := by
    change [Access.fetch (site.prepare s).pc 4] = [Access.fetch (site.prepare t).pc 4]
    rw [destination]
  have bodies := public_trace bodyS bodyT (site.public_callee pc stack source)
  exact ⟨congrArg₂ List.append prep (congrArg₂ List.cons call bodies), productS.trans productT.symm⟩

end Crypto.X25519.Invert.RISCV64
