import Proofs.Ed25519PointDecode.RISCV64DispatchTrace
import Proofs.Ed25519PointEncode.RISCV64SerialChildren
import Proofs.Ed25519PointAdd.RISCV64FieldReplay

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_zero)
open Crypto.Ed25519.FePow.RISCV64 (Call completeEvents fieldAt field_view)
open Crypto.Poly1305.RISCV64 (Replay execute)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register)

inductive FieldTrace (base : Addr) : FieldOperation → CPU → List (List Access) → Prop where
  | mul {s out : CPU} {events : List (List Access)}
      (path : Replay Crypto.Ed25519.FeMul.RISCV64.instructions (base + BitVec.ofNat 64 mulOffset)
        s Crypto.Ed25519.FeMul.RISCV64.program events out) : FieldTrace base .mul s events
  | add {s : CPU} {a b c : List (List Access)}
      (path : Crypto.Ed25519.Add.RISCV64.Path (base := base + BitVec.ofNat 64 addOffset) s a b c) :
      FieldTrace base .add s (a ++ b ++ c)
  | sub {s : CPU} {a b c : List (List Access)}
      (path : Crypto.Ed25519.Sub.RISCV64.Path (base := base + BitVec.ofNat 64 subOffset) s a b c) :
      FieldTrace base .sub s (a ++ b ++ c)
  | freeze {s : CPU} {a b : List (List Access)}
      (path : Crypto.Ed25519.Freeze.RISCV64.Path (base + BitVec.ofNat 64 freezeOffset) s a b) :
      FieldTrace base .freeze s (a ++ b)
  | pow (call : Call (base + BitVec.ofNat 64 powOffset)) :
      FieldTrace base .pow call.cpu (completeEvents call.clipped 255)

theorem FieldTrace.paired {base : Addr} {op : FieldOperation} {s t : CPU} {a b : List (List Access)}
    (left : FieldTrace base op s a) (right : FieldTrace base op t b)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) (link : s.reg 1#5 = t.reg 1#5)
    (arg0 : s.reg 10#5 = t.reg 10#5) (arg1 : s.reg 11#5 = t.reg 11#5)
    (arg2 : op ≠ .freeze → s.reg 12#5 = t.reg 12#5)
    (exponent : op = .pow → fieldAt s (s.reg 11#5) = fieldAt t (t.reg 11#5)) : a = b := by
  cases left with
  | mul path =>
    cases right with
    | mul other =>
      apply Crypto.Ed25519.FeMul.RISCV64.public_trace path other
      refine ⟨pc, ?_⟩
      intro r listed
      simp only [Crypto.Ed25519.FeMul.RISCV64.publicRegisters, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (reg_zero _).trans (reg_zero _).symm
      · exact sp
      · exact arg0
      · exact arg1
      · exact arg2 (by decide)
      · exact link
  | add path =>
    cases right with
    | add other =>
      exact Crypto.Ed25519.Add.RISCV64.path_public path other ⟨pc, sp, link, arg2 (by decide), arg0, arg1⟩
  | sub path =>
    cases right with
    | sub other =>
      exact Crypto.Ed25519.Sub.RISCV64.path_public path other ⟨pc, sp, link, arg2 (by decide), arg0, arg1⟩
  | freeze path =>
    cases right with
    | freeze other =>
      exact Crypto.Ed25519.Freeze.RISCV64.path_public path other ⟨pc, link, sp, arg1, arg0⟩
  | pow call =>
    cases right with
    | pow other =>
      apply Crypto.Ed25519.FePow.RISCV64.events_paired _ 255 (by decide)
      exact ⟨sp, arg0, arg1, arg2 (by decide), link,
        by simpa only [Crypto.Ed25519.FePow.RISCV64.Call.clipped, view_register, field_view] using exponent rfl⟩

theorem matching_arguments {base : Addr} {s t entered other : CPU} {stage : FieldStage}
    (left : FieldCallEntry base stage s entered) (right : FieldCallEntry base stage t other)
    (addresses : ∀ r ∈ stage.args, r.2.address base s = r.2.address base t) :
    ∀ r ∈ stage.args.map Prod.fst, entered.reg r = other.reg r := by
  have agree := left.arguments.trans ((List.map_congr_left addresses).trans right.arguments.symm)
  generalize stage.args = args at agree ⊢
  induction args with
  | nil => simp
  | cons arg rest ih =>
    simp only [List.map_cons, List.cons.injEq] at agree
    intro r hit
    rcases List.mem_cons.mp hit with rfl | inside
    · exact agree.1
    · exact ih agree.2 r inside

theorem stage_arguments_paired (base : Addr) (i : Fin candidateStages.size) {s t : CPU}
    (pcS : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (pcT : t.pc = base + BitVec.ofNat 64 (stageAt i).startPC)
    (sp : s.reg 2#5 = t.reg 2#5) (output : i.val = 22 → s.reg 8#5 = t.reg 8#5)
    (choice : i.val = 19 → s.reg 18#5 = t.reg 18#5) :
    let a := execute (stageCode i) s
    let b := execute (stageCode i) t
    a.reg 10#5 = b.reg 10#5 ∧ a.reg 11#5 = b.reg 11#5 ∧
      ((stageAt i).call ≠ .freeze → a.reg 12#5 = b.reg 12#5) := by
  have publicAddresses : ∀ arg ∈ (stageAt i).args,
      Argument.address base s arg.2 = Argument.address base t arg.2 := by
    intro arg hit
    have uses : ∀ (r n : Reg) (off : Nat), (r, .regOffset n off) ∈ (stageAt i).args → (n = 8#5 ∧ i.val = 22) ∨ (n = 18#5 ∧ i.val = 19) := by
      fin_cases i <;> simp (config := {decide := true}) [stageAt, candidateStages, stackArguments, freezeArguments] <;> aesop
    cases found : arg with
    | mk reg source =>
      cases source with
      | stack off => simp only [Argument.address, sp]
      | literal off => rfl
      | regOffset register off =>
        rcases uses reg register off (found ▸ hit) with ⟨target, last⟩ | ⟨chosen, root⟩
        · simp only [Argument.address, target, output last]
        · simp only [Argument.address, chosen, choice root]
  have agree := matching_arguments (stage_argument_effect base i s pcS) (stage_argument_effect base i t pcT) publicAddresses
  have checked : ∀ j : Fin candidateStages.size,
      10#5 ∈ (stageAt j).args.map Prod.fst ∧ 11#5 ∈ (stageAt j).args.map Prod.fst ∧
        ((stageAt j).call ≠ .freeze → 12#5 ∈ (stageAt j).args.map Prod.fst) := by
    decide +kernel
  exact ⟨agree _ (checked i).1, agree _ (checked i).2.1, fun nonfreeze => agree _ ((checked i).2.2 nonfreeze)⟩

structure StageTrace (base : Addr) (i : Fin candidateStages.size) (s : CPU)
    (seen : List (List Access)) : Prop where
  entry : s.pc = base + BitVec.ofNat 64 (stageAt i).startPC
  child : ∃ tail, FieldTrace base (stageAt i).call (execute (stageCode i) s) tail ∧
    seen = Crypto.Ed25519.PublicKey.RISCV64.observePolyCode (stageCode i) s ++ tail

theorem StageTrace.paired {base : Addr} {i : Fin candidateStages.size} {s t : CPU} {a b : List (List Access)}
    (left : StageTrace base i s a) (right : StageTrace base i t b)
    (sp : s.reg 2#5 = t.reg 2#5) (output : i.val = 22 → s.reg 8#5 = t.reg 8#5)
    (choice : i.val = 19 → s.reg 18#5 = t.reg 18#5)
    (exponent : let p := execute (stageCode i) s; let q := execute (stageCode i) t
      (stageAt i).call = .pow → fieldAt p (p.reg 11#5) = fieldAt q (q.reg 11#5)) : a = b := by
  obtain ⟨aChild, pathA, observedA⟩ := left.child
  obtain ⟨bChild, pathB, observedB⟩ := right.child
  have argsA := stage_argument_effect base i s left.entry
  have argsB := stage_argument_effect base i t right.entry
  obtain ⟨arg0, arg1, arg2⟩ := stage_arguments_paired base i left.entry right.entry sp output choice
  rw [observedA, observedB, stageObservations_paired i (left.entry.trans right.entry.symm),
    pathA.paired pathB (argsA.pc.trans argsB.pc.symm) (argsA.stack.trans (sp.trans argsB.stack.symm))
      (argsA.link.trans argsB.link.symm) arg0 arg1 arg2 exponent]

end Crypto.Ed25519.PointDecode.RISCV64
