import Proofs.Ed25519ScalarAdd.X86Access
import Proofs.Ed25519ScalarMul.X86Trace
import Proofs.Secp256k1PointDouble.X86Borrowed
import Proofs.P256PointLoad.X86Public

namespace Crypto.Secp256k1.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Ed25519.ScalarMul.X86_64 (reordered)

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000

theorem leaf_accesses (s : Cpu) (i : Instr) (form : Crypto.Ed25519.ScalarAdd.X86_64.LocalForm i) :
    Crypto.Kzg.FrMul.X86_64.dataAccesses s i = Crypto.Ed25519.ScalarAdd.X86_64.dataAccesses s i := by
  cases form with
  | scalar attached =>
    obtain ⟨op, len⟩ := i
    obtain ⟨shape, eq⟩ := attached
    change op = shape.op at eq
    subst op
    cases shape <;> rfl
  | select _ _ _ _ _ same => subst i; rfl
  | selectRegister _ _ _ _ same => subst i; rfl

private theorem add_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.X86_64.LocalReplay.DataGrants a ops s) : Crypto.Ed25519.ScalarAdd.X86_64.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.Ed25519.ScalarAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (leaf_accesses s i kind).symm.trans seen, allowed⟩, ih checked.2 tail⟩

private theorem add_trace {bytes : List (Array UInt8)} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (path : Crypto.Ed25519.ScalarAdd.X86_64.Replay bytes base a s ops events t) :
    events = Crypto.X86_64.LocalReplay.observe ops s := by
  induction path with
  | nil => rfl
  | @step s t i rest events data live fetched kind seen grants tail ih =>
    have observed := (leaf_accesses s i kind).trans seen
    simp only [Crypto.X86_64.LocalReplay.observe, Crypto.Kzg.FrMul.X86_64.observe, observed, Option.getD_some, ← ih]


structure PublicFrame (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rbx = t.regs.get .rbx
  pool : s.regs.get .r15 = t.regs.get .r15
  coefficient : s.regs.get .r14 = t.regs.get .r14

private theorem argument_public {s t : Cpu} (same : PublicFrame s t) (slot : Slot) :
    argumentAddress s slot = argumentAddress t slot := by
  simp only [argumentAddress, same.stack, same.coefficient]

private theorem entered_public {base : Val} {i : CallIndex} {s t : Cpu}
    (same : PublicFrame s t) (a : Entered base i s (entered i s)) (b : Entered base i t (entered i t)) :
    Crypto.P256.ModMul.X86_64.PublicPointers (reordered (entered i s)) (reordered (entered i t)) :=
  ⟨a.stack.trans (congrArg (fun p => p - 8#64) same.stack |>.trans b.stack.symm),
    a.output.trans ((argument_public same _).trans b.output.symm),
    a.left.trans ((argument_public same _).trans b.left.symm),
    a.right.trans ((argument_public same _).trans b.right.symm),
    a.modulus.trans (same.pool.trans b.modulus.symm)⟩

private theorem child_public_leaf {s t : Cpu} (pc : s.rip = t.rip)
    (same : Crypto.P256.ModMul.X86_64.PublicPointers (reordered s) (reordered t)) :
    Crypto.AES128CTR.X86_64.PublicRegisters Crypto.Ed25519.ScalarAdd.X86_64.addressRegisters s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [Crypto.Ed25519.ScalarAdd.X86_64.addressRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  exacts [same.result, same.left, same.right, same.table, same.stack]

private theorem leaf_public {a b : Authority} {base : Val} {s t : Cpu} (kind : FieldOp)
    (entryA : s.rip = base) (entryB : t.rip = base)
    (imageA : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base s)
    (imageB : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base t)
    (codeA : CodeAuthority (fieldImage kind) base a) (codeB : CodeAuthority (fieldImage kind) base b)
    (grantsA : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode kind) s)
    (grantsB : Crypto.X86_64.LocalReplay.DataGrants b (fieldCode kind) t)
    (inputsA : fieldInputs kind s) (inputsB : fieldInputs kind t)
    (liveA : (execute (fieldCode kind) s).ms = none)
    (liveB : (execute (fieldCode kind) t).ms = none)
    (same : Crypto.P256.ModMul.X86_64.PublicPointers (reordered s) (reordered t)) :
    Crypto.X86_64.LocalReplay.observe (fieldCode kind) s = Crypto.X86_64.LocalReplay.observe (fieldCode kind) t := by
  have claim (kind : FieldOp) (nonmul : kind = .add ∨ kind = .sub)
      (imageA : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base s)
      (imageB : Crypto.X86_64.LocalReplay.loaded (fieldImage kind) base t)
      (codeA : CodeAuthority (fieldImage kind) base a) (codeB : CodeAuthority (fieldImage kind) base b)
      (grantsA : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode kind) s)
      (grantsB : Crypto.X86_64.LocalReplay.DataGrants b (fieldCode kind) t)
      (liveA : (execute (fieldCode kind) s).ms = none)
      (liveB : (execute (fieldCode kind) t).ms = none) :
      Crypto.X86_64.LocalReplay.observe (fieldCode kind) s = Crypto.X86_64.LocalReplay.observe (fieldCode kind) t := by
    have checked : Crypto.Ed25519.ScalarAdd.X86_64.checkFragment (fieldImage kind) 0 (fieldCode kind) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have safe : (fieldCode kind).all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have path : Crypto.Ed25519.ScalarAdd.X86_64.checkedPath (fieldCode kind) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    obtain ⟨eventsA, traceA⟩ := Crypto.Ed25519.ScalarAdd.X86_64.fragment_replay checked (by simpa using entryA)
      imageA codeA (add_grants safe grantsA) liveA
    obtain ⟨eventsB, traceB⟩ := Crypto.Ed25519.ScalarAdd.X86_64.fragment_replay checked (by simpa using entryB)
      imageB codeB (add_grants safe grantsB) liveB
    exact (add_trace traceA).symm.trans ((traceA.public_trace traceB path
      (child_public_leaf (entryA.trans entryB.symm) same)).trans (add_trace traceB))
  cases kind
  · have aLive : s.ms = none := Crypto.Poly1305.X86_64.execute_live_before _ _ liveA
    have bLive : t.ms = none := Crypto.Poly1305.X86_64.execute_live_before _ _ liveB
    have aValues := Crypto.P256.PointLoad.X86_64.mul_inputs (reordered s) inputsA.1 aLive inputsA.2.2 inputsA.2.1
    have bValues := Crypto.P256.PointLoad.X86_64.mul_inputs (reordered t) inputsB.1 bLive inputsB.2.2 inputsB.2.1
    exact Crypto.Ed25519.ScalarMul.X86_64.reorderedPublic s t (entryA.trans entryB.symm) aLive bLive aValues bValues same
  · exact claim .add (.inl rfl) imageA imageB codeA codeB grantsA grantsB liveA liveB
  · exact claim .sub (.inr rfl) imageA imageB codeA codeB grantsA grantsB liveA liveB

private theorem argument_observed (dst : GPR) (slot : Slot) (s : Cpu) :
    Image.parent.observes s (argument dst slot) = some [] := by
  by_cases coefficient : slot.val = 9 <;>
    simp [argument, coefficient, Crypto.P256.PointLoad.X86_64.moveArgument, Crypto.P256.PointLoad.X86_64.addressArgument,
      Image.observes, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

private theorem args_public (i : CallIndex) {s t : Cpu} (pc : s.rip = t.rip) (a : s.ms = none) (b : t.ms = none) :
    parentTrace (arguments (operation i)) s = parentTrace (arguments (operation i)) t := by
  let op := operation i
  let d := argument .rdi op.left
  let l := argument .rsi op.right
  let r := Crypto.P256.PointLoad.X86_64.moveArgument .rdx .r15
  let m := argument .rcx op.dst
  have noData (q : Cpu) : Image.parent.observes q r = some [] := by rfl
  have shape (q : Cpu) (live : q.ms = none) :
      parentTrace [d, l, r, m] q =
        [(q.rip, d, []), (q.rip + BitVec.ofNat 64 d.len, l, []),
          (q.rip + BitVec.ofNat 64 d.len + BitVec.ofNat 64 l.len, r, []),
          (q.rip + BitVec.ofNat 64 d.len + BitVec.ofNat 64 l.len + BitVec.ofNat 64 r.len, m, [])] := by
    let first := withArgument q .rdi (argumentAddress q op.left) d.len
    let second := withArgument first .rsi (argumentAddress first op.right) l.len
    have hd : X86.step d q = first := argument_step q .rdi op.left live
    have hl : X86.step l first = second := argument_step first .rsi op.right live
    have hr : X86.step r second = withArgument second .rdx (second.regs.get .r15) 3 :=
      move_state second .rdx .r15 live
    have dData (s : Cpu) : Image.parent.observes s d = some [] := argument_observed _ _ _
    have lData (s : Cpu) : Image.parent.observes s l = some [] := argument_observed _ _ _
    have rData (s : Cpu) : Image.parent.observes s m = some [] := argument_observed _ _ _
    simp only [parentTrace, dData, lData, rData, noData, Option.getD_some]
    rw [hd, hl, hr]
    rfl
  change parentTrace [d, l, r, m] s = parentTrace [d, l, r, m] t
  rw [shape s a, shape t b, pc]

private theorem call_public {base : Val} {a b : Authority} {i : CallIndex} {s t : Cpu}
    (same : PublicFrame s t) (left : CallGrants base a i s) (right : CallGrants base b i t)
    {u v : Crypto.P256.ModAdd.Words}
    (effA : FieldEffect (operation i).kind (entered i s) (performed i s) u)
    (effB : FieldEffect (operation i).kind (entered i t) (performed i t) v) :
    callTrace i s = callTrace i t := by
  have prepA := prepare (operation i) s left.live
  have prepB := prepare (operation i) t right.live
  have enteredA := entered_effect base i s left.live left.site left.target
  have enteredB := entered_effect base i t right.live right.site right.target
  have branch : callEvent i (execute (arguments (operation i)) s) =
      callEvent i (execute (arguments (operation i)) t) := by
    unfold callEvent
    rw [prepA.pc, prepB.pc, same.pc, prepA.stack, prepB.stack, same.stack]
  rw [callTrace, callTrace, args_public i same.pc left.live right.live, branch]
  have leaves := leaf_public (operation i).kind enteredA.pc enteredB.pc left.childImage right.childImage
    left.childExec right.childExec left.childData right.childData left.operands right.operands
    effA.live effB.live (entered_public same enteredA enteredB)
  rw [leaves]

private theorem frame_after {base : Val} {i : CallIndex} {s t : Cpu} {a b : Authority}
    (same : PublicFrame s t) (left : CallGrants base a i s) (right : CallGrants base b i t)
    {u v : Crypto.P256.ModAdd.Words}
    (effA : FieldEffect (operation i).kind (entered i s) (performed i s) u)
    (effB : FieldEffect (operation i).kind (entered i t) (performed i t) v) :
    PublicFrame (performed i s) (performed i t) := by
  have a := entered_effect base i s left.live left.site left.target
  have b := entered_effect base i t right.live right.site right.target
  have coeffA := effA.coefficient
  have coeffB := effB.coefficient
  refine ⟨(effA.pc.trans a.link).trans (effB.pc.trans b.link).symm, ?_,
    effA.output.trans (a.parentOutput.trans (same.output.trans (effB.output.trans b.parentOutput).symm)), ?_,
    coeffA.trans (a.parentCoefficient.trans (same.coefficient.trans (coeffB.trans b.parentCoefficient).symm))⟩
  · rw [effA.stack, effB.stack, a.stack, b.stack, same.stack]
  · have keepA : (entered i s).regs.get .r15 = s.regs.get .r15 := a.parentModulus
    have keepB : (entered i t).regs.get .r15 = t.regs.get .r15 := b.parentModulus
    rw [effA.constants, effB.constants, keepA, keepB, same.pool]

theorem arithmetic_trace_public {base : Val} {a b : Authority} {indices : List CallIndex}
    {s t outA outB : Cpu} (same : PublicFrame s t)
    (grantsA : ArithmeticGrants base a indices s) (grantsB : ArithmeticGrants base b indices t)
    (runA : CallSequence base a indices s outA) (runB : CallSequence base b indices t outB) :
    arithmeticTrace indices s = arithmeticTrace indices t := by
  induction runA generalizing t outB with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ effA _ ih =>
    cases runB with
    | cons _ _ _ _ _ _ _ _ effB rest =>
      exact congrArg₂ List.append (call_public same grantsA.1 grantsB.1 effA effB)
        (ih (frame_after same grantsA.1 grantsB.1 effA effB) grantsA.2 grantsB.2 rest)

end Crypto.Secp256k1.PointDouble.X86_64
