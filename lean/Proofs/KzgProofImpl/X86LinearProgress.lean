import Proofs.KzgProofImpl.X86LinearPass
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (Event)}
variable {j : Session c} {j' : Session d}

open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

def LinearCode (j : Session c) :=
  G1Lincomb.X86_64.CodeHeld c.adx (Edge.receiver c.adx c.base .linear) j.area

theorem Transit.progress_linear (a : Transit c .linear s u es)
    (before : Progress j fs u) (im : LinearCode j) (p : LinearPass c st u t gs) :
    Progress j (fs ++ gs) t ∧ Active c t := by
  obtain ⟨m,h⟩ := before
  have rights : ScopedAuthority j.area (linearAuth c u) :=
    ⟨j.rights.read,fun p hp => j.rights.write p hp.1,j.rights.exec⟩
  have held : G1Lincomb.X86_64.CodeHeld c.adx u.rip j.area := by rw [a.push.pc];exact im
  obtain ⟨out,path,ok⟩ := p.path.scheduled j.env rights held fs.length m h.held
  exact ⟨⟨out,.linear h.path path,h.allowed.append (p.path.borrowed_accesses rights),ok,
    h.frame.trans p.preserved.frame,p.path.keeps_platform.trans h.platform⟩,
    a.push.active.resume_overlay p.preserved⟩


end Crypto.Kzg.ProofImpl.X86_64
