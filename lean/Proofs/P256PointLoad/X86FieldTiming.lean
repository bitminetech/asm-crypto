import Proofs.Ed25519ScalarMul.X86Trace
import Proofs.P256PointLoad.X86Trace

namespace Crypto.P256.PointLoad.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 19500
set_option maxHeartbeats 9500000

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

theorem field_public {base : Val} {a b : Invocation base} {s t : Cpu} (op : FieldOp)
    (left : ChildReady a op s) (right : ChildReady b op t) (same : Crypto.P256.ModMul.X86_64.PublicPointers (reordered s) (reordered t)) :
    leafTrace op s = leafTrace op t := by
  have claim (op : FieldOp) (nonmul : op = .add ∨ op = .sub) (left : ChildReady a op s) (right : ChildReady b op t) :
      leafTrace op s = leafTrace op t := by
    let image := (Image.field op).bytes
    let location := (Image.field op).address base
    have checked : Crypto.Ed25519.ScalarAdd.X86_64.checkFragment image 0 (fieldCode op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have safe : (fieldCode op).all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have path : Crypto.Ed25519.ScalarAdd.X86_64.checkedPath (fieldCode op) = true := by
      rcases nonmul with rfl | rfl <;> decide +kernel
    have codeA : Crypto.Poly1305.X86_64.CodeAuthority image location a.authority :=
      ⟨(a.executable (.field op)).code, (a.executable (.field op)).separate⟩
    have codeB : Crypto.Poly1305.X86_64.CodeAuthority image location b.authority :=
      ⟨(b.executable (.field op)).code, (b.executable (.field op)).separate⟩
    obtain ⟨eventsA, traceA⟩ := Crypto.Ed25519.ScalarAdd.X86_64.fragment_replay checked (by simpa using left.entry)
      left.loaded codeA (add_grants safe left.data) left.live
    obtain ⟨eventsB, traceB⟩ := Crypto.Ed25519.ScalarAdd.X86_64.fragment_replay checked (by simpa using right.entry)
      right.loaded codeB (add_grants safe right.data) right.live
    exact (add_trace traceA).symm.trans ((traceA.public_trace traceB path
      (child_public_leaf (left.entry.trans right.entry.symm) same)).trans (add_trace traceB))
  cases op
  · exact Crypto.Ed25519.ScalarMul.X86_64.reorderedPublic s t (left.entry.trans right.entry.symm) left.running right.running (left.mul rfl) (right.mul rfl) same
  · exact claim .add (.inl rfl) left right
  · exact claim .sub (.inr rfl) left right

theorem call_public (i : Fin 9) {base : Val} {a b : Invocation base} {s t : Cpu}
    (leftEngine : Engine a s) (rightEngine : Engine b t) (same : PublicAddresses s t)
    (pcA : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (pcB : t.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (left : ChildReady a (operationAt i) (entered i s)) (right : ChildReady b (operationAt i) (entered i t)) :
    fieldTrace i s = fieldTrace i t := by
  have prepA := prepare_arguments i s leftEngine.running
  have prepB := prepare_arguments i t rightEngine.running
  have checked : ∀ j : Fin 9, checkPath (argumentOffset j) (callArguments j) = true := by decide +kernel
  have args := parent_public (checked i) same.pc prepA.live prepB.live (by rw [no_data, no_data])
  have branch : callEvent i (execute (callArguments i) s) = callEvent i (execute (callArguments i) t) := by
    unfold callEvent
    rw [prepA.pc, prepB.pc, same.pc, prepA.stack, prepB.stack, same.stack]
  have computed := field_public (operationAt i) left right (child_public i same leftEngine.running rightEngine.running
    pcA pcB (child_canonical a i))
  simp only [fieldTrace, callTrace, args, branch, computed]

private theorem parent_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [parentTrace, List.length_cons, ih]

private theorem leaf_length (ops : List Instr) (s : Cpu) :
    (Crypto.X86_64.LocalReplay.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.X86_64.LocalReplay.observe, Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]

theorem field_trace_length (i : Fin 9) (s : Cpu) :
    (fieldTrace i s).length = (callArguments i).length + 1 + (fieldCode (operationAt i)).length := by
  simp only [fieldTrace, callTrace, leafTrace, List.length_append, List.length_cons, List.length_nil, parent_length, leaf_length]

end Crypto.P256.PointLoad.X86_64
