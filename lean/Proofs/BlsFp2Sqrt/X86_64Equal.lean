import Proofs.BlsFp2Sqrt.X86Clipped
import Proofs.BlsFp2Sqrt.X86Finish
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg platformState byteView)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFp6Neg (readFp2)

def instructionBound : Nat := 1550000

set_option maxRecDepth 16000 in
theorem whole_pair {base : Val} {c d : Invocation base} (pub : SamePublic c d) :
    ∃ x y events, events.length ≤ instructionBound ∧
      LinkedReplay (family base) c.authority c.cpu events x ∧
      LinkedReplay (family base) d.authority d.cpu events y ∧ CallResult c x ∧ CallResult d y := by
  obtain ⟨e0,n0,p0,q0,p,q⟩ := capture_pair pub
  obtain ⟨p1,q1,e1,n1,a1,b1,x1,y1⟩ := norm_calls pub p q (BodyMemory.captured c) (BodyMemory.captured d)
  obtain ⟨p2,q2,e2,n2,a2,b2,x2,y2⟩ := norm_latch_pair pub x1 y1
  obtain ⟨p3,q3,e3,n3,a3,b3,x3,y3⟩ := midpoint_pair pub x2 y2
  obtain ⟨p4,q4,e4,n4,a4,b4,x4,y4⟩ := delta_pair pub x3 y3
  obtain ⟨p5,q5,e5,n5,a5,b5,x5,y5⟩ := candidate_pair pub x4 y4
  obtain ⟨p6,q6,e6,n6,a6,b6,x6,y6⟩ := orient_pair pub x5 y5
  obtain ⟨p7,q7,e7,n7,a7,b7,x7,y7⟩ := imaginary_pair pub x6 y6
  obtain ⟨p8,q8,e8,n8,a8,b8,x8,y8⟩ := output_pair pub x7 y7
  obtain ⟨p9,q9,e9,n9,a9,b9,x9,y9⟩ := finish_pair pub x7 y7 x8 y8
  let pathC := (((((((((p0.append a1).append a2).append a3).append a4).append a5).append a6).append a7).append a8).append a9)
  let pathD := (((((((((q0.append b1).append b2).append b3).append b4).append b5).append b6).append b7).append b8).append b9)
  refine ⟨p9,q9,_,?_,pathC,pathD,finish_result x7 x8 x9 ⟨_,pathC⟩,finish_result y7 y8 y9 ⟨_,pathD⟩⟩
  simp only [List.length_append,instructionBound]
  omega

structure Result {base : Val} (c : Resources base) (out : Cpu) : Prop where
  status : out.regs.get .rax = if accepted c.cpu then 0#64 else 10#64
  value : ∀ a, reference (inputValue c.cpu) = some a → resultValues out.mem (outputArea c.cpu).base = a
  failure : accepted c.cpu = false → ∀ p, (outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  frame : ∀ p, (scope base c.cpu).protected p → ¬(frame c.cpu).Contains p →
    ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none

structure Shared {base : Val} (left right : Resources base) : Prop where
  input : (inputArea left.cpu).base = (inputArea right.cpu).base
  output : (outputArea left.cpu).base = (outputArea right.cpu).base
  stack : left.cpu.regs.get .rsp = right.cpu.regs.get .rsp
  link : left.cpu.mem.readSize .q (returnArea left.cpu).base =
    right.cpu.mem.readSize .q (returnArea right.cpu).base
  status : accepted left.cpu = accepted right.cpu

def Resources.Environment {base : Val} (c : Resources base) := Crypto.X86_64.Environment (scope base c.cpu)

private theorem output_agreement {base : Val} (c : Resources base) {s : Cpu} {m : Mem}
    (held : KeepsBorrowed (scope base c.cpu) s.mem.read m.read) :
    resultValues m (outputArea c.cpu).base = resultValues s.mem (outputArea c.cpu).base := by
  have coefficient (i : Fin 2) :
      BlsFpMul.X86_64.readLimbs m ((outputArea c.cpu).base+BitVec.ofNat 64 (48 * i.val)) =
      BlsFpMul.X86_64.readLimbs s.mem ((outputArea c.cpu).base+BitVec.ofNat 64 (48 * i.val)) := by
    have room : 48 * i.val+48 ≤ (outputArea c.cpu).bytes := by
      have := i.isLt
      change 48 * i.val+48 ≤ 96
      omega
    exact limbs_kept _ _ (regionSlice (outputArea c.cpu) (48 * i.val) 48)
      (regionSlice_valid _ _ _ c.outputValid room) (by change 48 ≤ 48; decide)
      (fun p h => held p (.inr (.inr (regionSlice_inside _ _ _ c.outputValid room p h))))
  have first := coefficient 0
  simp only [show BitVec.ofNat 64 (48*(0 : Fin 2).val) = 0#64 by rfl,BitVec.add_zero] at first
  have second : BlsFpMul.X86_64.readLimbs m ((outputArea c.cpu).base+48#64) =
      BlsFpMul.X86_64.readLimbs s.mem ((outputArea c.cpu).base+48#64) := coefficient 1
  rw [BlsFp2Inverse.X86_64.limbs_view,BlsFp2Inverse.X86_64.limbs_view] at first second
  unfold resultValues readFp2
  rw [first,second]

def Executed {base : Val} (c : Resources base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    ∃ serial, LinkedReplay (family base) c.authority c.cpu events serial ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p

theorem realize {base : Val} (c : Resources base) (env : c.Environment)
    {out : Cpu} {events : List Event}
    (path : LinkedReplay (family base) (clipped c).authority c.cpu events out)
    (serial : CallResult (clipped c) out) :
    ∃ actual, Executed c env events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, run, held⟩ := path.scheduled env (clipped c).permissions (image_held (clipped c)) 0 c.cpu.mem (fun _ _ => rfl)
  have init : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [init] at run
  have full := widen_serial (clipped_subset c) path
  have dynamic := widen_schedule (clipped_subset c) run
  have unchanged p (away : ¬(scope base c.cpu).exclusive p) :=
    path.keeps_unwritable p (fun h => away ((clipped c).permissions.write p h))
  refine ⟨_, ⟨dynamic, out, full, unchanged⟩,
    ⟨serial.status, ?_, ?_, ?_, serial.pc, serial.stack, serial.saved, serial.platform, serial.live⟩,
    path.borrowed_accesses (clipped c).permissions⟩
  · intro value eq
    exact (output_agreement c held).trans (serial.value value eq)
  · intro no p owns
    exact (held p (.inr (.inr owns))).trans (serial.failure no p owns)
  · intro p owns outside output
    exact (held p owns).trans (serial.frame p owns outside output)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Resources
  Environment := Resources.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun c env events out => Executed c env events out
  costed := fun c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic := Shared

private theorem equal_for : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨_,_,events,limit,native,_,value,_⟩ := whole_pair (.refl (clipped c))
    obtain ⟨out,schedule,result,accesses⟩ := realize c env native value
    exact ⟨out,events,schedule,limit,result,
      fun event present access member => (List.mem_singleton.mp member).symm ▸ accesses event present⟩
  · intro base c d envC envD same _
    obtain ⟨_,_,events,_,nativeC,nativeD,valueC,valueD⟩ := whole_pair (c := clipped c) (d := clipped d) ⟨same.input, same.output, same.stack, same.link, same.status⟩
    obtain ⟨outC,scheduleC,_,_⟩ := realize c envC nativeC valueC
    obtain ⟨outD,scheduleD,_,_⟩ := realize d envD nativeD valueD
    exact ⟨outC,outD,events,events.length,⟨scheduleC,rfl⟩,⟨scheduleD,rfl⟩⟩
  · intro base c env profile events out cost proof
    exact proof.1

namespace Baseline.bls_fp2_sqrt

def requirements : Stateless.Requirements := (@specification ⟨false⟩).requirements
omit build in
theorem equal : Stateless.Equal requirements := @equal_for ⟨false⟩
#print axioms equal

end Baseline.bls_fp2_sqrt

namespace Accelerated.bls_fp2_sqrt

def requirements : Stateless.Requirements := (@specification ⟨true⟩).requirements
omit build in
theorem equal : Stateless.Equal requirements := @equal_for ⟨true⟩
#print axioms equal

end Accelerated.bls_fp2_sqrt

end Crypto.BlsFp2Sqrt.X86_64
