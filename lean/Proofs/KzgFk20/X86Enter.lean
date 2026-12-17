import Proofs.KzgComputeCells.X86ExtendRun
import Proofs.KzgFk20.X86Gate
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

structure Boundary (rom : Region → Prop) (w : Session) (b : Bool) (s : Cpu) : Prop where
  separate : ∀ p, (w.area rom).shared p → ¬(w.area rom).exclusive p

  rights : ScopedAuthority (w.area rom) (w.auth b)
  main : G1Lincomb.X86_64.Held (mainFamily w.adx w.base) (w.area rom)

structure Entered (rom : Region → Prop) (w : Session) (b : Bool) (s : Cpu) (env : Ambient rom w)
    (events : Events) (u : Cpu) : Prop where
  path : LinkedSchedule (mainFamily w.adx w.base) (w.auth b) env.schedule 0 s events u
  allowed : Allowed rom w events
  platform : abiPlatform u = abiPlatform s
  gate : AtGate rom w b s u



private theorem platform {s t : Cpu} (e : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s) :
    abiPlatform t = abiPlatform s :=
  congrArg (fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2)) e

theorem physical (p : w.Parent b s es t) (d : Boundary rom w b s) (env : Ambient rom w) :
    ∃ u, LinkedSchedule (mainFamily w.adx w.base) (w.auth b) env.schedule 0 s es u ∧
      Allowed rom w es ∧ abiPlatform u = abiPlatform s ∧ Joined rom w t u ∧
      ∀ p, (w.area rom).shared p → (view u).cells p = (view s).cells p := by
  obtain ⟨m,path,same⟩ := p.scheduled env.schedule d.rights d.main 0 s.mem (fun _ _ => rfl)
  have eq : ({s with mem := s.mem} : Cpu) = s := by cases s;rfl
  rw [eq] at path
  refine ⟨_,path,p.borrowed_accesses d.rights,platform p.keeps_platform,⟨rfl,rfl,fun _ => rfl,rfl,?_⟩,?_⟩
  · intro ptr hp
    have e : t.mem.read ptr = m.read ptr := (same ptr hp).symm
    simp only [borrow,view,byteView,Arm64.Memory.ofFn,e]
  · intro ptr hp
    have e : t.mem.read ptr = m.read ptr := (same ptr (.inl hp)).symm
    have z := e.symm.trans (p.keeps_unwritable ptr (fun ow => d.separate ptr hp (d.rights.write ptr ow)))
    simp only [view,byteView,Arm64.Memory.ofFn,z]

theorem Admission.enter (c : Admission rom w b st s) (d : Boundary rom w b s)
    (env : Ambient rom w)  :
    ∃ u, Entered rom w b s env (w.startEvents (borrow rom w s)) u := by
  obtain ⟨u,path,allowed,plat,seen,held⟩ := physical c.opened.path d env
  exact ⟨u,path,allowed,plat,c.atGate seen held⟩

#print axioms Admission.enter

end Session

end Crypto.Kzg.Fk20.X86_64
