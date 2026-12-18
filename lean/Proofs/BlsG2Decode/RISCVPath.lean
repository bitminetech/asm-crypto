import Proofs.BlsG2Decode.RISCVWrapperResources

set_option maxRecDepth 22000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ScheduledCode)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsG2Decode.Image (riscvInstructions)

structure Path (scope : BorrowScope) (env : MemorySchedule scope.protected) (tick : Nat)
    (m : Machine) (s : CPU) (events : List (List Access)) (n : Machine) (t : CPU) : Prop where
  run : Tracked env tick m s events n t
  state : StateAgrees n t
  system : SystemRegistersAgree m n
  owned : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)

theorem Path.append {scope : BorrowScope} {env : MemorySchedule scope.protected} {tick : Nat}
    {m n k : Machine} {s t u : CPU} {first last : List (List Access)}
    (a : Path scope env tick m s first n t) (b : Path scope env (tick + first.length) n t last k u) :
    Path scope env tick m s (first ++ last) k u := by
  refine ⟨a.run.append b.run,b.state,a.system.trans b.system,?_⟩
  intro e he access ha
  rcases List.mem_append.mp he with first | last
  · exact a.owned e first access ha
  · exact b.owned e last access ha

theorem Path.frame {scope : BorrowScope} {env : MemorySchedule scope.protected} {tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)} (a : Path scope env tick m s events n t)
    (p : Addr) (held : scope.protected p) (outside : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p :=
  keep_if_owned a.run a.owned held outside

theorem Path.read_stack {base : Addr} {initial s t : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {m n : Machine} {events : List (List Access)}
    (path : Path (scopeAt base initial) env tick m s events n t)
    (before : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true) :
    ∀ p, (fullStack initial).Contains p → t.mem.canRead p 1 = true :=
  fun p hit => (path.run.grants p (.inr (.inl hit))).2 (before p hit)

theorem Path.write_stack {base : Addr} {initial s t : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {m n : Machine} {events : List (List Access)}
    (path : Path (scopeAt base initial) env tick m s events n t)
    (before : ∀ p, (fullStack initial).Contains p → s.mem.canWrite p 1 = true) :
    ∀ p, (fullStack initial).Contains p → t.mem.canWrite p 1 = true :=
  fun p hit => (path.run.grants p (.inr (.inl hit))).1.trans (before p hit)

theorem retire_no_data {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick off : Nat} {ops : List Op} {machine : Machine}
    (checked : checkFragment riscvInstructions off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (noMem : ops.filterMap Op.memoryOperand = [])
    (trace : observations ops (view (scopeAt base initial) s) = observations ops s)
    (h : Resources base initial) (code : ScheduledCode env riscvInstructions base s)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (observations ops s) n t ∧
      BorrowAgreement (scopeAt base initial).protected (runDecoded ops s) t := by
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  obtain ⟨n,t,run,observed,system,agree,owned⟩ := retire_ambient_fragment checked pc align code
    (DataGrants.no_memory _ _ noMem) (DataGrants.no_memory _ _ noMem) trace h.ram board state
  exact ⟨n,t,⟨run,observed,system,owned⟩,agree⟩

#print axioms Path.append
#print axioms Path.frame
#print axioms Path.read_stack
#print axioms Path.write_stack
#print axioms retire_no_data

end Crypto.BlsG2Decode.RISCV64
