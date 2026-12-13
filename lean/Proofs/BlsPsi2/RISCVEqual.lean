import Proofs.BlsPsi2.RISCVObservations
import Proofs.BlsPsi2.RISCVAmbientSchedule
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Affine.RISCV64 (SailPath)
open Crypto.BlsFp6Mul.RISCV64 (view view_register)

def SailExecution {base : Addr} {c : Caller base} (env : c.Environment)
    (events : List (List Access)) (out : CPU) : Prop :=
  (∃ final, SailPath env.schedule (affineInverseBase base c.cpu) 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final) ∧
  ∃ physical, FullPath base c.cpu c.cpu events physical ∧
    readState physical.mem (c.cpu.reg 10) = reference (originalPoint c.cpu) ∧
    ∀ p, ¬(scope base c.cpu).exclusive p → physical.mem.cells p = c.cpu.mem.cells p

structure Result {base : Addr} (c : Caller base) (out : CPU) : Prop where
  value : readState out.mem (pointArea c.cpu).base = reference (originalPoint c.cpu)
  status : out.reg 10 = 0#64
  returns : out.pc = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  regs : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : out.reg 3 = c.cpu.reg 3 ∧ out.reg 4 = c.cpu.reg 4
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(pointArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem result_agreement {base : Addr} (c : Caller base) {s t : CPU}
    (same : BorrowAgreement (scope base c.cpu).protected s t) :
    readState s.mem (pointArea c.cpu).base = readState t.mem (pointArea c.cpu).base := by
  have part (i : Fin 3) :
      readCoordinate s.mem (coordinateArea (pointArea c.cpu).base i).base =
      readCoordinate t.mem (coordinateArea (pointArea c.cpu).base i).base := by
    apply read_agrees _ rfl (coordinate_valid c.point.extent i)
    exact fun p held => same.memory p (.inr (.inl (coordinate_inside c.point.extent i p held)))
  exact congrArg₂ Prod.mk (part 0) (congrArg₂ Prod.mk (part 1) (part 2))

attribute [local irreducible] affineCPU finalCPU fullTrace in
set_option maxRecDepth 14000 in
theorem realize {base : Addr} (c : Caller base) (env : c.Environment) {a u : CPU} {events}
    (path : AffineNative (affineCall (clip c)) (affineCPU (clip c).cpu) events a)
    (r : AffineResult (affineCall (clip c)) a) (o : Outer (clip c) a u) :
    ∃ out, SailExecution env (fullTrace (clip c).cpu a u events) out ∧ Result c out ∧
      ∀ event ∈ fullTrace (clip c).cpu a u events, ∀ access ∈ event.map memoryEvent,
        CallAccess (scope base c.cpu) access := by
  obtain ⟨final,out,physical,history,done⟩ :=
    (full_native path r o).retire env 0 rfl (BorrowAgreement.refl _ _) env.board env.initial
  have serial := outer_serial path r o
  have reg (r : Reg) : out.reg r = (finalCPU u).reg r := by
    rw [done.clipped, view_register]
    simp only [CPU.reg, done.related.registers]
  have pc : out.pc = (finalCPU u).pc := by rw [done.clipped]; exact done.related.pc.symm
  have values : readState out.mem (pointArea c.cpu).base = readState (finalCPU u).mem (pointArea (clip c).cpu).base := by
    rw [← result_agreement c done.related, done.clipped]
    simp only [readState, coordinate_view]
    rfl
  have terminal := values.trans (serial.point.trans (congrArg reference (original_view _ _)))
  have serialValue := (result_agreement c done.related).trans terminal
  refine ⟨out,⟨⟨final,history,done.agrees,done.stable⟩,physical,done.raw,serialValue,done.frame⟩,
    ⟨terminal, (reg _).trans serial.status,
    pc.trans serial.pc, (reg _).trans serial.sp, fun i => (reg _).trans (serial.regs i),
    ⟨(reg _).trans serial.platform.1, (reg _).trans serial.platform.2⟩, ?_⟩, ?_⟩
  · intro p within outsideStack outsidePoint
    exact (done.related.memory p within).symm.trans
      (done.frame p (fun hit => hit.elim outsidePoint outsideStack))
  · intro event seen access member
    obtain ⟨a,accessed,rfl⟩ := List.mem_map.mp member
    exact full_accesses path r o event seen a accessed

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Caller
  Environment := fun {_} c => c.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env profile events out cost => SailExecution env events out ∧ cost = (events.map profile).sum
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_psi2

noncomputable def requirements : Stateless.Requirements := specification.requirements

attribute [local irreducible] affineCPU fullTrace in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨a,_,events,bound,path,_,r,_⟩ := affine_pair (clip c) (clip c) ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨u,o⟩ := outer path r
    obtain ⟨out,scheduled,result,allowed⟩ := realize c env path r o
    exact ⟨out,fullTrace (clip c).cpu a u events,scheduled,full_bound (clip c).cpu a u events bound,result,allowed⟩
  · intro base c d envC envD same profile
    obtain ⟨a,b,events,_,pc,pd,rc,rd⟩ := affine_pair (clip c) (clip d) same
    obtain ⟨u,x⟩ := outer pc rc
    obtain ⟨v,y⟩ := outer pd rd
    obtain ⟨left,hc,_,_⟩ := realize c envC pc rc x
    obtain ⟨right,hd,_,_⟩ := realize d envD pd rd y
    have matching := full_trace_public rc rd x y same events
    have delivered : SailExecution envD (fullTrace (clip c).cpu a u events) right := by
      rw [matching]
      exact hd
    let trace := fullTrace (clip c).cpu a u events
    exact ⟨left,right,trace,(trace.map profile).sum,⟨hc,rfl⟩,⟨delivered,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_psi2
end Crypto.BlsPsi2.RISCV64
