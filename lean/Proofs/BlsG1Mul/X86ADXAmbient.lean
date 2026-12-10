import Proofs.BlsG1Mul.X86ADXAmbientResources
import Proofs.BlsG1Mul.Infinity

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsG1Double (pointRegion pointValue onCurve readPoint decode coordinates)
open Crypto.BlsG1Mul.Standard.X86_64 (scheduled_owned linked_weaken clipped_subset)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.HMACSHA256 (BorrowedNative)
open EthLib.Cryptography.Bls (G1 Fp)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def nativeInput (s : Cpu) : G1 Fp := decode (readPoint (byteView s.mem) (s.regs.get .rdi))
def nativeScalar (s : Cpu) : Nat := (readLimbs s.mem (s.regs.get .rsi)).value

structure AmbientResult {base : Val} (c : Call base) (t : Cpu) : Prop where
  value : pointValue (byteView t.mem) (c.cpu.regs.get .rdx) =
    coordinates (Crypto.BlsG1Mul.reference (nativeScalar c.cpu) (nativeInput c.cpu))
  projective : G1.projectiveEq (decode (readPoint (byteView t.mem) (c.cpu.regs.get .rdx)))
    (G1.mulNat (nativeInput c.cpu) (nativeScalar c.cpu)) = true
  rip : t.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : t.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  status : t.regs.get .rax = 0#64
  live : t.ms = none
  platform : platformState t = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    t.mem.read p = c.cpu.mem.read p

theorem caller_input {base : Val} (c : Call base) :
    pointValue (byteView c.cpu.mem) (c.cpu.regs.get .rdi) = coordinates (nativeInput c.cpu) := by
  exact (Crypto.BlsG1Double.point_value _ _).trans
    (Crypto.BlsG1Double.decode_coordinates _ c.canonicalInput).symm

theorem schedule {base : Val} (c : Call base) (env : Environment (scopeAt base c.cpu))
    {out : Cpu} {events : List Event} (path : LinkedReplay (family base) c.clipped c.cpu events out)
    (serial : ScalarResult c.cpu out (Crypto.BlsG1Mul.reference (nativeScalar c.cpu) (nativeInput c.cpu))) :
    ∃ t, LinkedSchedule (family base) c.authority env 0 c.cpu events t ∧ AmbientResult c t ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have owned := path.borrowed_accesses c.scoped
  have weak := linked_weaken (clipped_subset c.authority (scopeAt base c.cpu) (imageAt base)) path
  obtain ⟨mem,walk,data⟩ := scheduled_owned weak env owned c.codeHeld 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at walk
  let f := {out with mem := mem}
  have answer : pointValue (byteView f.mem) (c.cpu.regs.get .rdx) =
      coordinates (Crypto.BlsG1Mul.reference (nativeScalar c.cpu) (nativeInput c.cpu)) := by
    refine (Crypto.BlsG1Add.Standard.X86_64.ADX.point_agrees _ _ _ c.outputValid ?_).trans serial.value
    intro p hit
    have h := data p (.inr (.inl hit))
    simp only [f,byteView,Arm64.Memory.ofFn,← h]
  have bound : nativeScalar c.cpu < 2^256 := (readLimbs c.cpu.mem (c.cpu.regs.get .rsi)).value_lt
  have goal := Crypto.BlsG1Mul.reference_projective_all (nativeScalar c.cpu) (nativeInput c.cpu) bound c.curve
  have decoded := (Crypto.BlsG1Mul.decoded_point answer).2
  refine ⟨f,walk,⟨answer,?_,serial.returned.pc,serial.returned.stack,serial.returned.saved,
    serial.returned.status,serial.returned.live,?_,?_⟩,owned⟩
  · rw [decoded]; exact goal
  · exact path.keeps_platform
  · intro p held apart
    have h := serial.frame p (fun h => apart (.inr h)) (fun h => apart (.inl h))
    exact (data p held).trans (by simpa only [byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using h)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {base} c => Environment (scopeAt base c.cpu)
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := AmbientResult
  stepBound := fun _ => traceBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := ScalarPublic a.cpu b.cpu

namespace ambient
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨a,_,events,path,_,answer,_,count⟩ := scalar_serial_pair c.cpu c.cpu c.serial c.serial
      ⟨rfl,rfl,rfl,rfl,rfl⟩ (nativeInput c.cpu) (nativeInput c.cpu) (caller_input c) (caller_input c)
    obtain ⟨out,walk,result,rights⟩ := schedule c env path answer
    exact ⟨out,events,walk,count.le,result,
      fun e member access hit => (List.mem_singleton.mp hit).symm ▸ rights e member⟩
  · intro base a b envA envB same _
    obtain ⟨x,y,events,pathA,pathB,resultA,resultB,_⟩ := scalar_serial_pair a.cpu b.cpu a.serial b.serial same
      (nativeInput a.cpu) (nativeInput b.cpu) (caller_input a) (caller_input b)
    obtain ⟨outA,walkA,_,_⟩ := schedule a envA pathA resultA
    obtain ⟨outB,walkB,_,_⟩ := schedule b envB pathB resultB
    exact ⟨outA,outB,events,events.length,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

#print axioms equal
end ambient
end Crypto.BlsG1Mul.Standard.X86_64.ADX
