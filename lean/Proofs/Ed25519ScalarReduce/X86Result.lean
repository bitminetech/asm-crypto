import Proofs.Ed25519ScalarReduce.X86FinalValue
import Proofs.Ed25519ScalarReduce.ARMScheduled

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement)
open Crypto.X86_64 (Event ReportedAccess byteView byteView_read64 platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open EthLib.Base.ByteOrder (toLE)

def blockAt (m : Mem) (p : Val) : Vector UInt8 32 := ARM64.blockAt (byteView m) p

def inputAt (s : Cpu) : Vector UInt8 64 :=
  blockAt s.mem (inputRegion s).base ++ blockAt s.mem ((inputRegion s).base + 32#64)

theorem blockAt_words (m : Mem) (p : Val) : blockAt m p = toLE 32 (readLimbs m p).value := by
  rw [blockAt, ARM64.blockAt_words]
  simp only [Crypto.P256.ModAdd.ARM64.readLimbs, readLimbs, ← byteView_read64]

private theorem Invocation.ref_value {base : Val} (call : Invocation base) {events answer left right}
    (values : SumWords base call.cpu left right) (run : FinalRun call events answer) :
    toLE 32 answer.value = reference (inputAt call.cpu) := by
  rw [run.reduced values, inputAt, blockAt_words, blockAt_words, reference_append,
    ARM64.words_decode, ARM64.words_decode]
  rfl

def Invocation.Environment {base : Val} (call : Invocation base) :=
  Crypto.X86_64.Environment (scopeAt base call.cpu)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  bytes : blockAt out.mem (outputRegion call.cpu).base = reference (inputAt call.cpu)
  pc : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0
  nonvolatile : ∀ i : Fin 6, out.regs.get (savedReg i) = call.cpu.regs.get (savedReg i)
  platform : platformState out = platformState call.cpu
  frame : ∀ p, (scopeAt base call.cpu).protected p → ¬ (outputRegion call.cpu).Contains p →
    ¬ (scratchRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

attribute [local irreducible] afterReturn afterFinal

theorem result_from_schedule {base : Val} (call : Invocation base) {events tail answer left right}
    (values : SumWords base call.cpu left right) (serial : FinalRun call events answer)
    (done : Returned call (events ++ tail) answer) (m : Mem)
    (memory : KeepsBorrowed (scopeAt base call.cpu) (afterReturn base call.cpu).mem.read m.read) :
    Result call {afterReturn base call.cpu with mem := m} := by
  have outputAgreement : readLimbs m (outputRegion call.cpu).base =
      readLimbs (afterReturn base call.cpu).mem (outputRegion call.cpu).base :=
    read_limbs_of_agreement _ _ _ call.outputValid (by change 32 ≤ 32; decide)
      (fun p here => memory p (.inr (.inr here)))
  have stored : readLimbs (afterReturn base call.cpu).mem (outputRegion call.cpu).base = answer := by
    rw [done.memory]
    exact serial.written
  have value : blockAt m (outputRegion call.cpu).base = reference (inputAt call.cpu) := by
    rw [blockAt_words, outputAgreement, stored]
    exact call.ref_value values serial
  refine ⟨value, done.link, done.rsp, done.live, done.status, ?_, done.path.keeps_platform, ?_⟩
  · intro i
    exact (done.saved i).trans (call.saved_register_word (call.sum_bounds values) serial i)
  · intro p held external scratch
    refine (memory p held).trans (done.path.keeps_unwritable p ?_)
    intro allowed
    rcases call.permissions.write p allowed with spare | output
    · exact scratch spare
    · exact external output

theorem Invocation.scheduled {base : Val} (call : Invocation base) (env : call.Environment) :
    ∃ out events, LinkedRun base call.authority call.cpu events (afterReturn base call.cpu) ∧
      LinkedSchedule (family base) call.authority env 0 call.cpu events out ∧ Result call out ∧
      ∀ e ∈ events, CallAccess (scopeAt base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨left, right, numeric⟩ := call.sum_words
  obtain ⟨head, answer, body⟩ := call.final_run (call.sum_bounds numeric)
  obtain ⟨tail, ret⟩ := body.return_run
  obtain ⟨m, run, agreement⟩ := ret.path.scheduled env call.permissions call.code_protected 0 call.cpu.mem
    (KeepsBorrowed.refl _ _)
  have ordinary : ({call.cpu with mem := call.cpu.mem} : Cpu) = call.cpu := by cases call.cpu; rfl
  rw [ordinary] at run
  exact ⟨_, head ++ tail, ret.path, run, result_from_schedule call numeric body ret m agreement,
    ret.path.borrowed_accesses call.permissions⟩

end Crypto.Ed25519.ScalarReduce.X86_64
