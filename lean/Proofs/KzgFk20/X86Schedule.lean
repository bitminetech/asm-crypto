import Proofs.KzgComputeCells.X86ExtendRun
import Proofs.KzgFk20.X86Enter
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

open Crypto.X86_64 (Event platformState ReportedAccess Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

structure Protected (rom : Region → Prop) (w : Session) : Prop where
  main : G1Lincomb.X86_64.Held (mainFamily w.adx w.base) (w.area rom)
  linear : G1Lincomb.X86_64.CodeHeld w.adx (receiver w.adx w.base .linear) (w.area rom)
  roots : ∀ (r : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.Wrapper) j, j < byteLength r.bytes →
    (w.area rom).protected (r.address w.rootBase + BitVec.ofNat 64 j)
  multiply : ∀ j < byteLength Crypto.Kzg.RootsOfUnity.Qualified.X86_64.mulInstructions,
    (w.area rom).protected (Crypto.Kzg.RootsOfUnity.Qualified.X86_64.multiplyAddress w.rootBase + BitVec.ofNat 64 j)
  fft : G1Fft.X86_64.CodeHeld w.adx (receiver w.adx w.base .fft) (w.area rom)
  reversal : ∀ j < byteLength Crypto.KzgBitReversal.x86Instructions,
    (w.area rom).protected (w.reverseBase + BitVec.ofNat 64 j)
  compress : ∀ u : Cpu, u.rip = w.compressBase → u.ms = none →
    G1Lincomb.X86_64.Held (Crypto.BlsG1Compress.X86_64.linked w.compressBase (Crypto.BlsG1Compress.X86_64.affineEntry u)) (w.area rom)
private theorem rev_frame {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s t : Cpu} {ops : List Instr} {es : List Event}
    (run : Crypto.KzgBitReversal.X86_64.Replay bytes base a s ops es t)
    (p : Val) (readonly : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s t i tail events data live _ form seen grants _ ih =>
    obtain ⟨effect,touch,memory,_⟩ := Crypto.KzgBitReversal.X86_64.local_memory_effect i s s.mem data form live seen (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨u,present,writes,witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 u present p witness).2)
    exact ih.trans (by rw [memory]; exact effect.frame _ _ unstored)




inductive Schedule (w : Session) (b : Bool) {rom : Region → Prop} (env : Ambient rom w) :
    Nat → Cpu → Events → Cpu → Prop where
  | nil (k s) : Schedule w b env k s [] s
  | main {k s t es} (path : LinkedSchedule (mainFamily w.adx w.base) (w.auth b) env.schedule k s es t) :
      Schedule w b env k s es t
  | linear {k s t es e mem} (path : G1Lincomb.X86_64.Schedule w.adx (receiver w.adx w.base .linear)
      (linearAuth w b s e) env.schedule k {s with mem := mem} es t) :
      Schedule w b env k {s with mem := mem} es t
  | roots {k s t es mem} (path : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule w.rootBase
      (w.rootAuth b s) env.schedule k {s with mem := mem} es t) :
      Schedule w b env k {s with mem := mem} es t
  | fft {k s t es mem} (path : G1Fft.X86_64.Schedule w.adx (receiver w.adx w.base .fft)
      (fftAuth w b s) env.schedule k {s with mem := mem} es t) :
      Schedule w b env k {s with mem := mem} es t
  | reversal {k s t es} (path : Crypto.KzgBitReversal.X86_64.ScheduledExecution Crypto.KzgBitReversal.x86Instructions
      w.reverseBase (w.auth b) env.schedule k s es t) : Schedule w b env k s es t
  | compress {k s t es mem} (path : LinkedSchedule (Crypto.BlsG1Compress.X86_64.linked w.compressBase (Crypto.BlsG1Compress.X86_64.affineEntry s))
      (w.compressAuth b s) env.schedule k {s with mem := mem} es t) :
      Schedule w b env k {s with mem := mem} es t
  | append {k s t u es fs} (first : Schedule w b env k s es t)
      (last : Schedule w b env (k + es.length) t fs u) : Schedule w b env k s (es ++ fs) u

structure Serial (rom : Region → Prop) (w : Session) (b : Bool) (s : Cpu) (es : Events) (t : Cpu) : Prop where
  allowed : Allowed rom w es
  frame : ∀ p, ¬(w.auth b).writable p → t.mem.read p = s.mem.read p
  platform : abiPlatform t = abiPlatform s
  scheduled : ∀ (env : Ambient rom w) (tick : Nat) (mem : Mem),
    KeepsBorrowed (w.area rom) s.mem.read mem.read → ∃ out,
      w.Schedule b env tick {s with mem := mem} es {t with mem := out} ∧
      KeepsBorrowed (w.area rom) t.mem.read out.read

theorem Serial.append (a : Serial rom w b s es u) (g : Serial rom w b u fs t) :
    Serial rom w b s (es ++ fs) t := by
  refine ⟨fun e hp => (List.mem_append.mp hp).elim (a.allowed e) (g.allowed e),
    fun p hp => (g.frame p hp).trans (a.frame p hp),g.platform.trans a.platform,?_⟩
  intro env k mem same
  obtain ⟨v,left,mid⟩ := a.scheduled env k mem same
  obtain ⟨o,right,last⟩ := g.scheduled env (k + es.length) v mid
  exact ⟨o,.append left right,last⟩

private theorem abi {s t : Cpu} (e : platformState t = platformState s) :
    abiPlatform t = abiPlatform s :=
  congrArg (fun x => (x.1,x.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2)) e

variable (rights : ScopedAuthority (w.area rom) (w.auth b)) (held : Protected rom w)
include rights held

theorem serial_main (p : w.Parent b s es t) : Serial rom w b s es t := by
  refine ⟨p.borrowed_accesses rights,p.keeps_unwritable,abi p.keeps_platform,?_⟩
  intro env k mem h
  obtain ⟨out,path,same⟩ := p.scheduled env.schedule rights held.main k mem h
  exact ⟨out,.main path,same⟩

theorem serial_linear (a : w.IntoLinear b s u es e) (p : w.LinearPass b u t fs e) :
    Serial rom w b u fs t := by
  have run := p.path
  change G1Lincomb.X86_64.Walk w.adx u.rip (linearAuth w b u e) u fs t at run
  rw [a.pc] at run
  have sub : ScopedAuthority (w.area rom) (linearAuth w b u e) :=
    ⟨fun p h => rights.read p h,fun p h => rights.write p h.1,fun p h => rights.exec p h⟩
  refine ⟨run.borrowed_accesses sub,fun p hp => run.keeps_unwritable p (fun hit => hp hit.1),run.keeps_platform,?_⟩
  intro env k mem h
  obtain ⟨out,path,same⟩ := run.scheduled env.schedule sub held.linear k mem h
  exact ⟨out,.linear (s := u) path,same⟩

theorem serial_roots (a : w.IntoRoots b s u es 128) (p : w.RootsPass b u t fs) :
    Serial rom w b u fs t := by
  have run := p.path
  have sub : ScopedAuthority (w.area rom) (w.rootAuth b u) :=
    ⟨fun p h => rights.read p h.1,fun p h => rights.write p h.1,fun p h => rights.exec p h.1⟩
  refine ⟨run.borrowed_accesses sub,fun p hp => run.keeps_unwritable p (fun hit => hp hit.1),run.keeps_platform,?_⟩
  intro env k mem h
  obtain ⟨out,path,same⟩ := run.scheduled env.schedule sub held.roots held.multiply k mem h
  exact ⟨out,.roots (s := u) path,same⟩

theorem serial_fft (a : w.IntoFft b s u es 128) (p : w.FftPass b u t fs) :
    Serial rom w b u fs t := by
  have run := p.path
  change G1Fft.X86_64.Walk w.adx u.rip (fftAuth w b u) u fs t at run
  rw [a.pc] at run
  have sub : ScopedAuthority (w.area rom) (fftAuth w b u) :=
    ⟨fun p h => rights.read p h,fun p h => rights.write p h.1,fun p h => rights.exec p h⟩
  refine ⟨run.borrowed_accesses sub,fun p hp => run.keeps_unwritable p (fun hit => hp hit.1),run.keeps_platform,?_⟩
  intro env k mem h
  obtain ⟨out,path,same⟩ := run.scheduled env.schedule sub held.fft k mem h
  exact ⟨out,.fft (s := u) path,same⟩

theorem serial_reversal (a : w.IntoReversal b s u es 128) (p : w.ReversalPass b u t fs) :
    Serial rom w b u fs t := by
  have run := p.path
  refine ⟨run.borrowed_accesses rights,rev_frame run,abi run.keeps_platform,?_⟩
  intro env k mem h
  obtain ⟨out,path,same⟩ := run.scheduled env.schedule (run.borrowed_accesses rights) held.reversal k mem h
  exact ⟨out,.reversal path,same⟩

theorem serial_compress (a : w.IntoCompress b s u es e) (p : w.CompressPass b u t fs e) :
    Serial rom w b u fs t := by
  have run := p.path
  have sub : ScopedAuthority (w.area rom) (w.compressAuth b u) :=
    ⟨fun p h => rights.read p h.1,fun p h => rights.write p h.1,fun p h => rights.exec p h.1⟩
  refine ⟨run.borrowed_accesses sub,fun p hp => run.keeps_unwritable p (fun hit => hp hit.1),abi run.keeps_platform,?_⟩
  intro env k mem h
  obtain ⟨out,path,same⟩ := run.scheduled env.schedule sub (held.compress u a.pc a.live) k mem h
  exact ⟨out,.compress (s := u) path,same⟩

theorem Walk.serial (p : w.Walk b s es t) : Serial rom w b s es t := by
  induction p with
  | nil => exact ⟨(by intro _ h;cases h),fun _ _ => rfl,rfl,fun _ _ mem h => ⟨mem,.nil ..,h⟩⟩
  | main p => exact serial_main rights held p
  | linear a p => exact (serial_main rights held a.path).append (serial_linear rights held a p)
  | roots a p => exact (serial_main rights held a.path).append (serial_roots rights held a p)
  | fft a p => exact (serial_main rights held a.path).append (serial_fft rights held a p)
  | reversal a p => exact (serial_main rights held a.path).append (serial_reversal rights held a p)
  | compress a p => exact (serial_main rights held a.path).append (serial_compress rights held a p)
  | append _ _ first last => exact first.append last

#print axioms Walk.serial

end Session

end Crypto.Kzg.Fk20.X86_64
