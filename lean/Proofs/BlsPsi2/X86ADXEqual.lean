import Proofs.BlsPsi2.X86ADXObservations
import Proofs.BlsPsi2.X86ADXAmbient
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsPsi2.X86_64.ADX

local instance featureProfileX86ADXEqual : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scope base c.cpu)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : readState (byteView out.mem) (pointArea c.cpu).base = reference (originalPoint c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (incoming c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(pointArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

private theorem output_agreement {base : Val} (c : Invocation base) {s : Cpu} {m : Mem}
    (held : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    readState (byteView m) (pointArea c.cpu).base = readState (byteView s.mem) (pointArea c.cpu).base := by
  have part (i : Fin 3) :
      readCoordinate (byteView m) (coordinateArea (pointArea c.cpu).base i).base =
      readCoordinate (byteView s.mem) (coordinateArea (pointArea c.cpu).base i).base := by
    apply read_agrees _ rfl (coordinate_valid c.pointValid i)
    intro p hit
    exact congrArg (fun value => some (none,value))
      (held p (.inr (.inl (coordinate_inside c.pointValid i p hit))))
  exact congrArg₂ Prod.mk (part 0) (congrArg₂ Prod.mk (part 1) (part 2))

attribute [local irreducible] affineCPU finalCPU fullTrace in
set_option maxRecDepth 14000 in
theorem realize {base : Val} (c : Invocation base) (env : c.Environment) {a : Cpu}
    {r : AffineResult (affineCall c) a} {affineEvents scaleEvents : List Event} {route}
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall c).cpu (affineCall c).authority (affineCall c).cpu affineEvents a)
    (o : Outer c a r scaleEvents route) :
    ∃ actual, Scheduled c env 0 c.cpu (fullTrace base c.cpu a affineEvents scaleEvents route.events) actual ∧
      Result c actual ∧ ∀ e ∈ fullTrace base c.cpu a affineEvents scaleEvents route.events,
        CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨memory,run,held⟩ := schedule_full o path env 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have init : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [init] at run
  have serial := (outer_serial o).2
  exact ⟨_,run,⟨(output_agreement c held).trans serial.point,serial.status,serial.returns,serial.stack,serial.regs,
    serial.platform,fun p h os oo => (held p h).trans (serial.frame p os oo),serial.live⟩,full_accesses path o⟩

attribute [local irreducible] affineCPU finalCPU fullTrace in
theorem realize_ambient {base : Val} (c : Caller base) (env : c.Environment) {a : Cpu}
    {r : AffineResult (affineCall (clip c)) a} {affineEvents scaleEvents : List Event} {route}
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall (clip c)).cpu (affineCall (clip c)).authority
      (affineCall (clip c)).cpu affineEvents a)
    (o : Outer (clip c) a r scaleEvents route) :
    ∃ actual, AmbientScheduled c env (fullTrace base c.cpu a affineEvents scaleEvents route.events) actual ∧
      Result (clip c) actual ∧ ∀ e ∈ fullTrace base c.cpu a affineEvents scaleEvents route.events,
        CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨actual, scheduled, result, access⟩ := realize (clip c) env path o
  exact ⟨actual, ⟨schedule_original c scheduled, _, serial_original c path o, (outer_serial o).2.point,
    fun p outside => (outer_serial o).2.frame p (fun hit => outside (.inr hit))
      (fun hit => outside (.inl hit))⟩, result, access⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := fun c => Result (clip c)
  stepBound := fun _ => instructionBound
  scheduled := fun c env events out => AmbientScheduled c env events out
  costed := fun c env profile events out cost => AmbientScheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_psi2

def requirements : Stateless.Requirements := specification.requirements

attribute [local irreducible] affineCPU fullTrace in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base c env
    obtain ⟨a,_,events,bound,path,_,r,_⟩ := affine_pair (clip c) (clip c) ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨scaleEvents,route,o⟩ := outer r
    obtain ⟨out,scheduled,result,allowed⟩ := realize_ambient c env path o
    exact ⟨out,fullTrace base c.cpu a events scaleEvents route.events,scheduled,full_bound o bound,result,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ allowed event seen⟩
  · intro base c d envC envD same profile
    obtain ⟨a,b,events,_,pc,pd,rc,rd⟩ := affine_pair (clip c) (clip d) same
    obtain ⟨sx,nx,x⟩ := outer rc
    obtain ⟨sy,ny,y⟩ := outer rd
    obtain ⟨left,hc,_,_⟩ := realize_ambient c envC pc x
    obtain ⟨right,hd,_,_⟩ := realize_ambient d envD pd y
    have matching : fullTrace base c.cpu a events sx nx.events =
        fullTrace base d.cpu b events sy ny.events := full_trace_public x y same events
    have delivered : AmbientScheduled d envD (fullTrace base c.cpu a events sx nx.events) right := by
      rw [matching]
      exact hd
    let trace := fullTrace base c.cpu a events sx nx.events
    exact ⟨left,right,trace,(trace.map profile).sum,⟨hc,rfl⟩,⟨delivered,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_psi2
end Crypto.BlsPsi2.X86_64.ADX
