import Proofs.BlsFp2SignBit.X86StandardTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFp2SignBit.X86_64.StandardCall

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  word : out.mem.readSize .q (outputRegion c.cpu).base =
    reference (readLimbs c.cpu.mem (coefficient c.cpu false).base).bytes
      (readLimbs c.cpu.mem (coefficient c.cpu true).base).bytes
  status : out.regs.get .rax = 0#64
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  sp : stack out = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem transport {base : Val} {c : Invocation base} {serial : Cpu} {other : Mem}
    (ret : TailResult c serial) (platform : platformState serial = platformState c.cpu)
    (outside : ∀ p, ¬(scope base c.cpu).exclusive p → serial.mem.read p = c.cpu.mem.read p)
    (same : KeepsBorrowed (scope base c.cpu) serial.mem.read other.read) :
    Result c {serial with mem := other} := by
  refine ⟨?_, ret.status, ret.link, ret.sp, ret.live, ret.saved, platform, ?_⟩
  · have word : other.readSize .q (outputRegion c.cpu).base = serial.mem.readSize .q (outputRegion c.cpu).base := by
      apply Mem.readN_congr _ _ _ 8
      intro i fits
      exact same _ (.inr (.inr (caller_region_contains_offset _ c.outputValid i fits)))
    exact word.trans ret.word
  · intro p inside exterior
    exact (same p inside).trans (outside p exterior)

private theorem run_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out s t a b, Path c s t a b ∧
      LinkedSchedule (family base) c.authority env 0 c.cpu (events c s t a b) out ∧
      (events c s t a b).length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ events c s t a b, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨s, t, a, b, path⟩ := native_path c
  have image (r : Image) (i : Nat) (inside : i < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 i) :=
    .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) i inside⟩)
  obtain ⟨_, executed, same⟩ := path.replay.scheduled env c.permissions image 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at executed
  have result := transport path.result path.replay.keeps_platform
    (fun p outside => path.replay.keeps_unwritable p (fun writes => outside (c.permissions.write p writes))) same
  exact ⟨_, s, t, a, b, path, executed, path.length_le, result, path.replay.borrowed_accesses c.permissions⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (family base) c.authority env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_fp2_sign_bit

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, s, t, a, b, _, executed, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, executed, bound, result, fun e seen access member => (List.mem_singleton.mp member).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, s, t, l, r, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, u, v, x, y, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_fp2_sign_bit
end Crypto.BlsFp2SignBit.X86_64.StandardCall
