import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.RISCVExtendRun
import Proofs.KzgFk20.RISCVAdvances
import Proofs.KzgFk20.PadSpec

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.ExtendedCells.RISCV64 (coeff poly output table scope fixedRegion constants)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.RISCV64 (nested nested_holds history_keeps history_permissions history_readable)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.SailPort

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64.SailPort

open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.BlsSkToPk.RISCV64 (shifted restrictSchedule)
variable {entry serial actual physical out : CPU} {env : Ambient rom w} {tick : Nat}
variable {board₀ last : Machine}

theorem compress_advances (pass : w.CompressPass b s t es e) : Advances env entry s es t := by
  intro tick serial actual j seen same start board initial
  obtain ⟨c,ev,x,y,z,eq,run,rfl,restored⟩ := pass.witness
  have atStart := eq.trans seen
  have route := Crypto.BlsG1Compress.RISCV64.fk_route (parent := w.area rom) atStart
  have child : BorrowAgreement (Crypto.BlsG1Compress.RISCV64.scope w.compressBase c.cpu).protected serial actual :=
    ⟨same.pc,same.registers,fun p hp => same.memory p (route.protects p hp)⟩
  have pc : c.cpu.pc = serial.pc := by rw [atStart];rfl
  have regs : c.cpu.regs = serial.regs := by rw [atStart];rfl
  have init : RegistersAgree j c.cpu := by
    refine ⟨?_,?_⟩
    · rw [pc,same.pc];exact initial.regs.pc
    · intro r
      simp only [CPU.reg,regs,same.registers]
      exact initial.regs.gprs r
  let ctx : c.Environment := {
    schedule := restrictSchedule (shifted env.schedule tick) route.protects
    event i := env.event (tick + i)
    permitted i cpu := Crypto.Kzg.ComputeCells.RISCV64.restrict_event route (env.permitted (tick + i) cpu)
    machine := resumeRAM j c.cpu.mem
    board := board.replaceRAM _
    initial := resumeRAM_registers j c.cpu c.cpu.mem init
    ram := fun p hp => env.ram p (route.protects p hp) }
  obtain ⟨last,out,full,sail,total⟩ :=
    Crypto.BlsG1Compress.RISCV64.retire_fk c ctx run (Crypto.BlsG1Compress.RISCV64.fk_seen atStart) child board initial
  have finish : t = borrow rom w full := Crypto.BlsG1Compress.RISCV64.fk_recover atStart
    (restored.clipped.symm.trans total.clipped) (by intro p hp; rw [eq];exact restored.frame p hp) total.frame
  have held := Crypto.BlsG1Compress.RISCV64.ShiftedExecution.holds (env := shifted env.schedule tick) route.protects rfl sail
  have rights (i) (hi : i ∈ ev.all) (a) (ha : a ∈ i) :
      CallAccess (Crypto.BlsG1Compress.RISCV64.scope w.compressBase c.cpu) (Crypto.RISCV64.memoryEvent a) :=
    run.borrowed i hi a ha
  refine ⟨last,full,out,.compress ctx (fun _ _ => rfl) sail,fun i hi a ha => route.widen (rights i hi a ha),
    finish,⟨total.related.pc,total.related.registers,?_⟩,fun p hp =>
    total.frame p (fun h => hp (route.exclusive p h)),?_,total.agrees,total.stable⟩
  · intro p hp
    by_cases own : (Crypto.BlsG1Compress.RISCV64.scope w.compressBase c.cpu).exclusive p
    · exact total.related.memory p (.inr own)
    have no := held p hp (fun i hi a ha h => own ((rights i hi a ha).2.1 p h))
    exact (total.frame p own).trans ((same.memory p hp).trans no.symm)
  · intro r hr
    have g := pass.fixed r hr
    rw [seen,finish] at g
    exact g

#print axioms compress_advances

end Session

end Crypto.Kzg.Fk20.RISCV64
