import Proofs.KzgFk20.Transport
import Proofs.KzgComputeCells.X86ExtendRun
import Proofs.KzgFk20.X86Schedule
import Proofs.KzgFk20.PadSpec
import Proofs.BlsG1Mul.X86InfinityTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.X86_64
open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : Cpu} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : Cpu}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.ExtendedCells.X86_64 (coeff poly output table scope incoming fixedRegions)

open Crypto.Baseline (CallAccess AccessEvent EnvironmentAccess BorrowScope)
open Crypto.Kzg.ComputeCells.X86_64 (nested nested_holds history_keeps)

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm restricted_read restricted_write)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
open Crypto.X86_64 (savedReg)

structure Outcome (rom : Region → Prop) (w : Session) (st : TrustedSetup) (s t : Cpu) : Prop where
  output : w.req.Result st (view s) (view t)
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : abiPlatform t = abiPlatform s
  frame : ∀ p, (w.area rom).shared p → (view t).cells p = (view s).cells p

abbrev FinalPath (w : Session) (b : Bool) {rom : Region → Prop} (env : Ambient rom w) :=
  w.Schedule b env

theorem realize (c : Admission rom w b st s) (d : Boundary rom w b s)
    (held : Protected rom w) (env : Ambient rom w) (tick : Nat)
    (frame : ∀ p, (w.area rom).shared p → (view u).cells p = (view s).cells p)
    (plat : abiPlatform u = abiPlatform s)
    (suffix : c.origin.Suffix st (borrow rom w u) t es) :
    ∃ out, w.FinalPath b env tick u es out ∧ Allowed rom w es ∧ Outcome rom w st s out := by
  have r := suffix.result
  have path : w.Walk b (borrow rom w u) es t := suffix.path

  have run := path.serial d.rights held
  obtain ⟨mem,walk,same⟩ := run.scheduled env tick u.mem (fun _ _ => rfl)
  have start : ({u with mem := u.mem} : Cpu) = u := by cases u;rfl
  change w.Schedule b env tick {u with mem := u.mem} es {t with mem := mem} at walk
  rw [start] at walk
  refine ⟨_,walk,run.allowed,?_,r.pc,r.stack,r.live,r.saved,run.platform.trans plat,?_⟩
  · apply Request.Result.transfer (n := view t) r.output w.layout.valid
    intro p hp
    have cell : mem.read p = t.mem.read p := same p (.inr (.inl hp))
    simp only [view,byteView,Arm64.Memory.ofFn,cell]
  · intro p hp
    have eq := (same p (.inl hp)).trans (run.frame p (fun h => d.separate p hp (d.rights.write p h)))
    change mem.read p = u.mem.read p at eq
    simpa only [view,byteView,Arm64.Memory.ofFn,eq] using frame p hp

#print axioms realize

end Session

end Crypto.Kzg.Fk20.X86_64
