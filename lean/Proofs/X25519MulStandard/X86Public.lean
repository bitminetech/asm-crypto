import Proofs.X25519MulStandard.X86Native

namespace Crypto.X25519.Mul.Standard.X86_64


open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.Poly1305.X86_64 (Replay LocalForm localAccesses operationChecked operation_checked
  execute_append execute_live_before loadWord saveWord)
open Crypto.X86_64 (Event linear)

def publicEvents : List Instr → Cpu → List Event
  | [], _ => []
  | i :: tail, s => (s.rip, i, (localAccesses s i).getD []) :: publicEvents tail (step i s)

theorem publicEvents_append (a b : List Instr) (s : Cpu) :
    publicEvents (a ++ b) s = publicEvents a s ++ publicEvents b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, publicEvents, ih, execute, List.foldl_cons]

theorem replay_observes {base : Val} {authority : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (path : Replay instructions base authority s ops events t) :
    events = publicEvents ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ observed _ _ ih => simp [publicEvents, observed, ih]

def tickBytes (ops : List Instr) : Nat := (ops.map Instr.len).sum

theorem linear_address (s : Cpu) (ops : List Instr)
    (rules : ops.all (fun i => operationChecked i.op && linear i) = true)
    (live : (execute ops s).ms = none) :
    (execute ops s).rip = s.rip + BitVec.ofNat 64 (tickBytes ops) := by
  induction ops generalizing s with
  | nil => simp [execute, tickBytes]
  | cons i tail ih =>
    have first := List.all_eq_true.mp rules i List.mem_cons_self
    simp only [Bool.and_eq_true] at first
    obtain ⟨operation, straight⟩ := first
    have active := execute_live_before (i :: tail) s live
    have after := execute_live_before tail (step i s) live
    have pc := (operation_checked operation : LocalForm i).next_pc active after straight
    have remained := List.all_eq_true.mpr (fun j hit => List.all_eq_true.mp rules j (List.mem_cons_of_mem _ hit))
    change (execute tail (step i s)).rip = _
    rw [ih _ remained live, pc]
    simp only [tickBytes, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

/-- The paired relation tracks just the registers used by future memory accesses. -/
theorem observe_pair (pairs : Cpu → Cpu → Prop) {ops : List Instr} {s t : Cpu}
    (same : pairs s t) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (shape : ∀ i ∈ ops, LocalForm i ∧ linear i = true)
    (relation : ∀ i ∈ ops, ∀ a b : Cpu, a.ms = none → b.ms = none → pairs a b →
      localAccesses a i = localAccesses b i ∧ pairs (step i a) (step i b)) :
    publicEvents ops s = publicEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨form, straight⟩ := shape i List.mem_cons_self
    have activeS := execute_live_before (i :: tail) s liveS
    have activeT := execute_live_before (i :: tail) t liveT
    have afterS := execute_live_before tail (step i s) liveS
    have afterT := execute_live_before tail (step i t) liveT
    have next : (step i s).rip = (step i t).rip := by
      rw [form.next_pc activeS afterS straight, form.next_pc activeT afterT straight, pc]
    obtain ⟨data, pair⟩ := relation i List.mem_cons_self s t activeS activeT same
    simp only [publicEvents, pc, data]
    exact congrArg _ (ih pair next liveS liveT
      (fun j hit => shape j (List.mem_cons_of_mem _ hit))
      (fun j hit => relation j (List.mem_cons_of_mem _ hit)))

theorem pure_observe {ops : List Instr} {s t : Cpu}
    (pure : ∀ i ∈ ops, ∀ u, localAccesses u i = some [])
    (ready : ops.all (fun i => operationChecked i.op && linear i) = true)
    (pc : s.rip = t.rip) (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none) :
    publicEvents ops s = publicEvents ops t := by
  apply observe_pair (fun _ _ => True) trivial pc liveS liveT
  · intro i hit
    have checked := List.all_eq_true.mp ready i hit
    simp only [Bool.and_eq_true] at checked
    exact ⟨operation_checked checked.1, checked.2⟩
  · intro i hit u v _ _ _
    rw [pure i hit u, pure i hit v]
    exact ⟨rfl, trivial⟩

private theorem product_public_step (s t : Cpu) (i : Instr) (shape : i ∈ productForms)
    (same : ProductPointers s t) :
    localAccesses s i = localAccesses t i := by
  simp only [productForms, List.mem_append, List.mem_map, List.mem_range] at shape
  rcases shape with ((⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩) | ⟨k,hk,rfl⟩) | other
  · simp [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, same.left]
  · simp [memoryMultiply, localAccesses, Operand.locked,
      Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, same.right]
  · simp [saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, same.stack]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at other
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
        Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, same.stack]
    all_goals rfl

set_option maxRecDepth 8192 in
theorem product_observe {s t : Cpu} (same : ProductPointers s t) (pc : s.rip = t.rip)
    (liveS : (execute product s).ms = none) (liveT : (execute product t).ms = none) :
    publicEvents product s = publicEvents product t := by
  apply observe_pair ProductPointers same pc liveS liveT
  · intro i hit
    have all : product.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
    have ok := List.all_eq_true.mp all i hit
    simp only [Bool.and_eq_true] at ok
    exact ⟨operation_checked ok.1, ok.2⟩
  · intro i hit a b beforeA beforeB inputs
    obtain ⟨j, jhit, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp product_covered i hit)
    have form : i ∈ productForms := (of_decide_eq_true eq).symm ▸ jhit
    have stepA := (product_step a i form beforeA).1
    have stepB := (product_step b i form beforeB).1
    exact ⟨product_public_step a b i form inputs, ⟨stepB.left.trans (inputs.left.trans stepA.left.symm),
      stepB.right.trans (inputs.right.trans stepA.right.symm), stepB.stack.trans (inputs.stack.trans stepA.stack.symm),
      stepB.dest.trans (inputs.dest.trans stepA.dest.symm)⟩⟩

end Crypto.X25519.Mul.Standard.X86_64
