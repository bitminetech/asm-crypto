import Proofs.BlsPsi.X86ADXAmbient
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsPsi2 (readState)

structure Result {base : Val} (c : Caller base) (out : Cpu) : Prop where
  value : readState (byteView out.mem) (resultArea c.cpu).base = reference (originalPoint c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (incoming c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(resultArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

def trace (s : Cpu) (affine coords : List Event) (last : Cpu) : List Event :=
  affineTrace s ++ affine ++ coords ++ tailTrace last

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem realize {base : Val} (c : Caller base) (env : c.Environment) {a u : Cpu}
    {affineEvents coordinateEvents : List Event}
    (affine : Crypto.BlsG2Affine.X86_64.Path (affineCPU base c.cpu) (affineCall (clip c)).authority
      (affineCPU base c.cpu) affineEvents a)
    (coords : CoordinateRun (clip c) a u coordinateEvents) :
    ∃ actual, AmbientScheduled c env (trace c.cpu affineEvents coordinateEvents u) actual ∧
      Result c actual ∧ ∀ e ∈ trace c.cpu affineEvents coordinateEvents u,
        CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨tail,serial⟩ := complete_tail coords.result
  have path : Native (clip c) c.cpu (trace c.cpu affineEvents coordinateEvents u) (finished u) := by
    simpa only [trace,List.append_assoc] using Native.append (.wrapper (through_affine_setup (clip c)))
      (.append (.affine affine) (.append coords.path tail))
  obtain ⟨memory,run,held⟩ := path.schedule env 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have init : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [init] at run
  have point : readState (byteView memory) (resultArea c.cpu).base =
      readState (byteView (finished u).mem) (resultArea c.cpu).base := by
    apply point_agree c.resultValid
    intro p fit
    exact congrArg (fun b => some (none,b)) (held p (.inr (.inl fit)))
  have observed : AmbientScheduled c env (trace c.cpu affineEvents coordinateEvents u) {(finished u) with mem := memory} := by
    -- The scheduled memory accompanies the register state of the serial return.
    change AmbientScheduled c env (trace c.cpu affineEvents coordinateEvents u) _
    exact ⟨schedule_original c run,⟨_, serial_original c path, serial.point,
      fun p away => serial.memory p (fun h => away (.inr h)) (fun h => away (.inl h))⟩⟩
  refine ⟨_,observed,⟨point.trans serial.point,serial.status,serial.ret,serial.stack,serial.regs,?_,?_,serial.live⟩,
    path.borrowed⟩
  · exact path.platform
  · intro p inside outside result
    exact (held p inside).trans (serial.memory p outside result)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun c env events out => AmbientScheduled c env events out
  costed := fun c env _ events out cost => AmbientScheduled c env events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.cpu d.cpu

namespace bls_psi

def requirements : Stateless.Requirements := specification.requirements

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨s,_,affineEvents,bound,affine,_,serial,_⟩ := affine_pair (clip c) (clip c) ⟨rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨u,coords,done⟩ := through_coordinates serial
    obtain ⟨out,scheduled,result,allowed⟩ := realize c env affine done
    have number : (trace c.cpu affineEvents coords u).length ≤ instructionBound := by
      simp only [trace,instructionBound,List.length_append]
      have h := affine_prefix_bound c.cpu
      have b := coordinates_bound done
      have t := tail_bound u
      omega
    exact ⟨out,trace c.cpu affineEvents coords u,scheduled,number,result,
      fun event seen access member => (List.mem_singleton.mp member).symm ▸ allowed event seen⟩
  · intro base c d envC envD same _
    obtain ⟨a,b,affineEvents,_,pc,pd,rc,rd⟩ := affine_pair (clip c) (clip d) same
    obtain ⟨u,coordsC,runC⟩ := through_coordinates rc
    obtain ⟨v,coordsD,runD⟩ := through_coordinates rd
    obtain ⟨left,hc,_,_⟩ := realize c envC pc runC
    obtain ⟨right,hd,_,_⟩ := realize d envD pd runD
    have matching : trace c.cpu affineEvents coordsC u = trace d.cpu affineEvents coordsD v := by
      rw [trace,trace,affine_entry_public same c.live d.live,
        coordinate_run_public runC runD (affine_returned rc) (affine_returned rd) same.2.1,
        complete_tail_public runC.result runD.result same]
    rw [← matching] at hd
    exact ⟨left,right,trace c.cpu affineEvents coordsC u,_,⟨hc,rfl⟩,⟨hd,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

#print axioms equal

end bls_psi
end Crypto.BlsPsi.X86_64.ADX
