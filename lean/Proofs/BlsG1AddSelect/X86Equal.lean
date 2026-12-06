import Proofs.BlsG1AddSelect.X86Trace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 22000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Add (x86SelectInstructions)
open Crypto.BlsG1Add.X86_64 (point_agrees wrapperEvents loopTrace checkedLoop selectorTrace selectorOut selectorEnter
  selectorRelease Probe materialize probesTrace)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : pointValue (byteView out.mem) (layout c.cpu).out = (reference (firstPoint c.cpu) (secondPoint c.cpu)).1
  infinity : pointValue (byteView out.mem) (layout c.cpu).work = (reference (firstPoint c.cpu) (secondPoint c.cpu)).2
  pc : out.rip = c.cpu.mem.readSize .q (link c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(pointRegion (layout c.cpu).out).Contains p →
    ¬(layout c.cpu).infinity.Contains p → ¬(Crypto.BlsG1AddSelect.X86_64.stack c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

private theorem schedule {base : Val} (c : Invocation base) (env : Environment (scopeAt base c.cpu))
    {out : Cpu} {events : List Event} (path : LinkedReplay (family base) c.authority c.cpu events out)
    (serial : SerialResult c.cpu out) :
    ∃ final, LinkedSchedule (family base) c.authority env 0 c.cpu events final ∧ Result c final ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have held (r : Unit) (i : Nat) (hi : i < Crypto.Keccak256.byteLength ((family base).bytes r)) :
      (scopeAt base c.cpu).protected ((family base).address r+BitVec.ofNat 64 i) :=
    .inl (.inl (caller_region_contains_offset (code base) c.codeValid i hi))
  obtain ⟨mem,walk,data⟩ :=
    path.scheduled env c.permission held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at walk
  have words (p : Val) (ok : (pointRegion p).Valid)
      (protect : ∀ x, (pointRegion p).Contains x → (scopeAt base c.cpu).protected x) :
      pointValue (byteView mem) p = pointValue (byteView out.mem) p := by
    apply point_agrees _ _ _ ok
    intro addr hit
    have h := data addr (protect addr hit)
    simp only [byteView,Arm64.Memory.ofFn,h]
  have output := words (layout c.cpu).out c.resources.out (fun p h => .inr (.inl (c.resources.out_inside p h)))
  have scratch := words (layout c.cpu).work (infinity_valid c.resources) (fun p h => .inr (.inl (infinity_inside c.resources p h)))
  refine ⟨_,walk,⟨output.trans serial.value,scratch.trans serial.infinity,serial.ret,serial.stack,
    serial.saved,serial.live,serial.status,path.keeps_platform,?_⟩,path.borrowed_accesses c.permission⟩
  intro p granted noOut noScratch noStack
  exact (data p granted).trans (serial.frame p noOut noScratch noStack)

private theorem wrapper_count (code : List Instr) (s : Cpu) : (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents,List.length_cons,ih]

private theorem select_count (s : Cpu) (n : Nat) : (loopTrace s n).length = n * checkedLoop.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ k ih => simp only [loopTrace,List.length_append,wrapper_count,ih,Nat.succ_mul]

def stepsBound := selectorEnter.length+(Probe.body .sameS).length+(Probe.body .sameU).length+
  (Probe.body .secondZero).length+(Probe.body .firstZero).length+materialize.length+
  18 * checkedLoop.length+selectorRelease.length

theorem trace_count (s : Cpu) : (selectorTrace s).length = stepsBound := by
  simp only [selectorTrace,stepsBound,probesTrace,List.length_append,wrapper_count,select_count]
  omega

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := fun {base} c => Environment (scopeAt base c.cpu)
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_add_select

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨path,_,proof⟩ := serial c
    obtain ⟨out,walk,result,rights⟩ := schedule c env path proof
    exact ⟨out,_,walk,(trace_count c.cpu).le,result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base a b envA envB same _
    obtain ⟨pa,ra,sa⟩ := serial a
    obtain ⟨pb,rb,sb⟩ := serial b
    obtain ⟨outA,walkA,_,_⟩ := schedule a envA pa sa
    obtain ⟨outB,walkB,_,_⟩ := schedule b envB pb sb
    rw [← selector_public a b same ra rb] at walkB
    exact ⟨outA,outB,_,_,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

#print axioms equal

end bls_g1_add_select
end Crypto.BlsG1AddSelect.X86_64
