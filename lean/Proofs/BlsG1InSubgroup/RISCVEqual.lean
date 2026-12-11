import Proofs.BlsG1InSubgroup.RISCVPaired
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScheduledCode StateAgrees SystemRegistersAgree)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (canExec_cells_eq caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 22000
set_option maxHeartbeats 9000000

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.BlsG1Mul.Standard.RISCV64.imagesAt
  Crypto.BlsG1InSubgroup.Image.riscvInstructions
  Crypto.BlsFpMul.Standard.riscvInstructions Crypto.BlsFpAdd.StandardImage.riscvInstructions

def stationary (live : Addr → Prop) : MemorySchedule live := ⟨fun _ s => s.mem,fun _ _ _ _ => rfl⟩

private theorem code_for_schedule {P : Addr → Prop} {old next : MemorySchedule P}
    {chunks : List (Array UInt8)} {whereAt : Addr} {s : CPU}
    (code : ScheduledCode old chunks whereAt s)
    (allHeld : ∀ j < byteLength chunks + 2, P (whereAt + BitVec.ofNat 64 j)) :
    ScheduledCode next chunks whereAt s := by
  refine ⟨code.image,code.place,code.held,?_⟩
  intro tick cpu executable
  have same := canExec_cells_eq (next.advance tick cpu) cpu.mem whereAt (byteLength chunks + 2)
    (fun j hj => (next.preserves tick cpu _ (allHeld j hj)).symm)
  exact same.trans executable

private theorem EntryContext.for_schedule {base : Addr} {s : CPU} {m : Machine}
    {old next : MemorySchedule (scopeAt base s).protected} (e : EntryContext base s old m) :
    EntryContext base s next m := by
  refine ⟨e.memory, code_for_schedule e.wrapper ?_,e.wrapperValid,e.wrapperApart,
    code_for_schedule e.productCode ?_,e.product,code_for_schedule e.sumCode ?_,e.sum,e.ram,e.board,e.state⟩
  · intro j hj
    have held := caller_region_contains_offset (wrapperRegion base) e.wrapperValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inl held)))))
  · intro j hj
    have held := caller_region_contains_offset (Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (productAnchor base s).pc)
      e.product.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inl held))))))
  · intro j hj
    have held := caller_region_contains_offset (Crypto.BlsFpAdd.RISCV64.Standard.codeRegion (sumBase base))
      e.sum.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl held))))))))

private theorem RunInput.for_schedule {base : Addr} {s : CPU} {m : Machine} {p : G1 Fp}
    {old next : MemorySchedule (scopeAt base s).protected} (input : RunInput base s old m p) :
    RunInput base s next m p :=
  ⟨input.entry.for_schedule,input.pc,input.aligned,input.scalar,input.scalarValue,input.beta,input.point,
    input.curve,input.result,input.resultAlignment,input.resultWrite,input.stackApart,input.codeApart,input.link⟩

structure Call (base : Addr) where
  cpu : CPU
  machine : Machine
  point : G1 Fp
  entry : RunInput base cpu (stationary (scopeAt base cpu).protected) machine point

structure EnvironmentAt (scope : BorrowScope) where
  schedule : MemorySchedule scope.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess scope (event tick state)

abbrev Call.Environment {base : Addr} (c : Call base) := EnvironmentAt (scopeAt base c.cpu)

def SailExecution {base : Addr} {c : Call base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, MixedRun env.schedule 0 c.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree c.machine final

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun {base} c out => RunOutput base c.cpu out c.point
  stepBound := fun _ => callCount
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env profile events out cost => SailExecution env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_in_subgroup

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun proof => proof.1)
  · intro base c env
    obtain ⟨events,final,out,run,view,system,result,count,access⟩ :=
      retire (env := env.schedule) (tick := 0) c.entry.for_schedule
    exact ⟨out,events,⟨final,run,view,system⟩,count.le,result,by
      intro e he a ha
      obtain ⟨native,member,rfl⟩ := List.mem_map.mp ha
      exact access e he native member⟩
  · intro base a b envA envB same profile
    obtain ⟨events,finA,finB,outA,outB,runA,runB,viewA,viewB,hwA,hwB⟩ :=
      retire_pair (envA := envA.schedule) (envB := envB.schedule) (tick := 0)
        a.entry.for_schedule b.entry.for_schedule same
    exact ⟨outA,outB,events,(events.map profile).sum,⟨⟨finA,runA,viewA,hwA⟩,rfl⟩,⟨⟨finB,runB,viewB,hwB⟩,rfl⟩⟩

#print axioms equal

end bls_g1_in_subgroup
end Crypto.BlsG1InSubgroup.RISCV64
