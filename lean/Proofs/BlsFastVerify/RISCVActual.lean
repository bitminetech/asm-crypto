import Proofs.BlsFastVerify.RISCVRetire

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

open Crypto.BlsG1Compress.RISCV64 (Caller scope clip SerialPath ShiftedExecution retire_fk)
open Crypto.BlsKeyValidate.RISCV64 (shifted)
open Crypto.RISCV64.SailPort (resumeRAM resumeRAM_registers RegistersAgree)
open Crypto.BlsClearCofactor.RISCV64 (Retirement)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)

theorem compress_actual {c : Caller base} {ev : BlsG1Compress.RISCV64.Events}
    {aff bytes sign : CPU} (path : SerialPath (clip c) ev aff bytes sign)
    (inc : Included (scope base c.cpu) sc) (ctx : Ambient sc) (tick : Nat)
    (now : Live sc m c.cpu x) :
    ∃ n s y, Segment ctx tick m x (nativeEvents ev.all) n s y ∧
      BlsG1Compress.RISCV64.Result (clip c) (BlsFp6Mul.RISCV64.view (scope base c.cpu) s) ∧
      Retained c.cpu.mem s.mem ∧
      ∀ p, ¬(scope base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p := by
  have init : RegistersAgree m c.cpu := by
    refine ⟨?_,?_⟩
    · rw [now.agree.pc];exact now.state.regs.pc
    · intro i
      simp only [CPU.reg,now.agree.registers]
      exact now.state.regs.gprs i
  let sub := nested ctx inc tick
  let env : c.Environment := {
    schedule := sub.schedule
    event := sub.event
    permitted := sub.permitted
    machine := resumeRAM m c.cpu.mem
    board := now.board.replaceRAM _
    initial := resumeRAM_registers m c.cpu c.cpu.mem init
    ram := sub.ram }
  have same : BorrowAgreement (scope base c.cpu).protected c.cpu x :=
    ⟨now.agree.pc,now.agree.registers,fun p hp => now.agree.memory p (inc.protectedAt p hp)⟩
  obtain ⟨last,out,full,sail,total⟩ := retire_fk c env path rfl same now.board now.state
  have held := ShiftedExecution.holds (env := shifted ctx.schedule tick) inc.protectedAt rfl sail
  have rights : Crypto.BlsClearCofactor.RISCV64.Permits (scope base c.cpu) ev.all :=
    fun i hi a ha => path.borrowed i hi a ha
  have replay : Retirement ctx.schedule tick m x ev.all last out :=
    offset_retirement (offset := tick) (fun _ _ => rfl) (retire_compression sail)
  have stable := compression_stable total.raw
  have result := path.result
  rw [total.clipped] at result
  refine ⟨last,full,out,⟨.native replay,⟨now.board.of_system total.stable,total.agrees,
    ⟨total.related.pc,total.related.registers,?_⟩⟩,total.stable,nativeRights (inc.permissions rights)⟩,
    result,⟨stable.permissions,stable.keeps_read⟩,total.frame⟩
  intro p hp
  by_cases own : (scope base c.cpu).exclusive p
  · exact total.related.memory p (.inr own)
  have no := held p hp (fun i hi a ha h => own ((rights i hi a ha).2.1 p h))
  exact (total.frame p own).trans ((now.agree.memory p hp).trans no.symm)

#print axioms compress_actual

end Crypto.BlsFastVerify.RISCV64.Stages
